"""F5 no-typing, self-calibrated: a sextic through 7 values set with no typed numbers, no aimed press and
no assumed layout constants. Takes the mouse (only inside the PowerPoint window it opens). Run it in the
background; it writes f5_nt_full.json as it goes.

Model of one clamp (verified in f5_nt_clamp.json): with the value axis frozen at [0, hi], a bar dragged past
Graph's frame stores V with V/hi = 1 + m/(D - c), where D = R - L is the constructed distance from the
edge rectangle's side R to the helper side L that the chart's left edge snaps to, and c, m collect every
layout offset. c and m are *measured* here, from three calibration clamps whose values are read only as
ratios of baked lengths:
    V_i/hi_c = (len_i / ref_b) * (ref_c / IW_c)
ref = an untouched sample bar (West, 1st Qtr); IW_c = clipped length of a clamped bar in a bake with the
axis still frozen; len_i, ref_b from a bake after Auto is ticked again. Then, with the axis frozen at its
new automatic bounds, each target t_k is set by D_k = c + m/u_k, u_k = ALPHA*t_k + BETA (a rational
affine map, undone at the end). Finally: Auto, Column, trendline order 6, bake, read the curve as ratios.

Ground rule (owner, 2026-12-23): a person may make any shape whose size is a constructible combination of
lengths already on the slide (the shortcut); everything that carries such a shape into Graph's data must be
done in the UI. So the script itself may only *create* shortcut shapes: the coefficient squares, and each
helper of width D (D from the squares and the calibration bakes by field operations). It creates the helper
at an arbitrary spot; the mouse then drags it until its right side snaps onto the edge rectangle's right side
(so its left side is at R - D), and drags the chart until its left side snaps onto the helper's left side.

Calibration by mouse (no reading): one clamp at D_cal, then bake. Baked bars are not clipped and the bake is
at slide scale, so in the bake m = (clamped bar's end) - (last gridline), and the plot width IW = (last
gridline) - (axis line), with c = D_cal - IW. Rectangles are resized by their side handles until they snap
onto those edges: M = [last gridline, bar end]; G = [axis, last gridline], then G moved until its right side
snaps onto R, and C = [chart's left side, G's left side]. Then |M| = m and |C| = c are segments on the slide;
each D_k = c + m/u_k is a shortcut combination of them and the squares.

Stand-ins for menu picks / checkboxes done by COM: Insert Object, chart type, legend on, font autoscale off,
tick labels none, Auto (un)ticked, Add Trendline, Copy / Paste Special / Ungroup. Real mouse: edge rectangle,
datasheet copy/paste (7 points), every helper and chart move (snapped), every in-place resize, every bar
drag. Data reads by COM are for checking only; the final read-off only verifies the baked curve.

--squares: the input is a unit square and seven coefficient squares on slide 2 (blue +, red -), giving
P(s) = sum b_i s^i with s = (x - 4)/3 (s runs over [-1, 1] across the 7 categories). The 7 values
p_k = P((k - 4)/3) and the rational affine map u = ALPHA p + BETA into the clamp's range are shortcut
arithmetic on the square sides. After the read-off, _f5_extract.py takes the baked trendline out as the graph
of P by mouse: grouped with the two gridlines that bracket it and stretched by a snap to (v2 - v1)/(alpha hi)
units tall, stretched to 2 units wide, with the axis P = 0 snapped in as the top of two rectangles of height
(hi(1 + beta) - v1)/(alpha hi) units, and square b0 (copied from slide 2) snapped onto the axis at s = 0 as a check.

--video <out.mp4> <imageio-ffmpeg dir>: record the run with _f5_video.Recorder in raw mode (cursor, click ring,
edge zoom; no captions) to <out>.raw.mp4, with the caption timeline in <out>.raw.captions.json, then render
<out>.mp4 with f5_video_render.py. To change captions, edit the JSON and re-render; no new recording needed.
Shapes are labelled with text (right-aligned, so the grab point 30 pt in from the left stays off it).

Usage: py probe_f5_nt_full.py [--fast] [--squares] [--video out.mp4 pylib] -> f5_nt_full[_squares][_fast].json
"""
import ctypes, json, math, random, re, sys, time, zipfile
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import numpy as np
import win32gui
from warplab import _parse_geom, nodes
import _f5_nt as N, _f5_lock as H

SW = H.SW
N.FAST = "--fast" in sys.argv
SQUARES = "--squares" in sys.argv
JIT = int(sys.argv[sys.argv.index("--jitter") + 1]) if "--jitter" in sys.argv else None   # press offsets, seeded
AUDIT = "--audit" in sys.argv          # repeat the calibration clamp's push and drag at spread press offsets
OUTN = "f5_nt_full" + ("_squares" if SQUARES else "") + ("_fast" if N.FAST else "") + ("_video" if "--video" in sys.argv else "") + \
       (f"_jit{JIT}" if JIT is not None else "") + ("_audit" if AUDIT else "") + ".json"
from fractions import Fraction
# coefficient squares (--squares): b_0..b_6 of P(s); all P-constructible (e via exp_two/log, ln 5 via log)
B_IN = [math.sqrt(2) / 2, -math.pi / 3, math.sqrt(3) / 2, 2 ** (1 / 3), -math.e / 2, -(1 + math.sqrt(5)) / 4,
        math.log(5) / 2]
UNIT = 72.0                                            # unit square side (a default inserted shape, 1 in)
r2, r3, c2 = math.sqrt(2), math.sqrt(3), 2 ** (1 / 3)
T = [2 + r2 / 2, math.pi, 2 + r3, 4 + c2 / 4, 3 * r3, 4 + r2, math.sqrt(30)]
ALPHA, BETA = 1 / 14, 1 / 160                       # u in [0.20, 0.40]
CAL_CAT, CAL_UNITS = 1, 7                              # one calibration clamp at D_cal = 7 unit squares
# Legend on with font autoscale off: for chart widths >= 345 pt the legend is a fixed 92 pt, the plot is the
# chart width minus a constant, and the clamp sits ~103 pt past the plot (f5_nt_fixedplot_legend.json).
out = dict(targets=T, alpha=ALPHA, beta=BETA, cal=[], clamps=[])
random.seed(7 if JIT is None else JIT)
JR = random.Random(1000 + (JIT or 0))
pj = lambda: (JR.random(), JR.random()) if JIT is not None else None              # anywhere on the border handle
bj = lambda: (JR.randint(-3, 2), JR.randint(-2, 2), JR.uniform(0.2, 0.8)) if JIT is not None else None   # bar end


def save(): json.dump(out, open(OUTN, "w"), indent=1, default=str)


VID = None
if "--video" in sys.argv:
    _i = sys.argv.index("--video"); sys.path.insert(0, sys.argv[_i + 2])
    from _f5_video import Recorder
    VOUT, PYLIB = sys.argv[_i + 1], sys.argv[_i + 2]
    VRAW = VOUT.rsplit(".", 1)[0] + ".raw.mp4"           # footage only; captions go to <raw>.captions.json
    VID = Recorder(VRAW, (420, 0, SW, H.SH - 40), fps=6, raw=True)          # 6 fps: lighter on memory
    VID.masks = [(1600, 0, SW, 48)]                     # right end of the title bar (account area)


def say(title, text, note=""):
    if VID: VID.say(title, text, note)


def card(title, body, secs):
    if VID: VID.card(title, body, secs)


def speed(n):
    if VID: VID.set_speed(n)


def label(S, text, align="r", size=12):
    """Text inside a shape, for the video only. No autofit, so the shape keeps its size."""
    if not VID: return
    tf = S.TextFrame; tf.AutoSize = 0; tf.WordWrap = -1
    tf.MarginLeft = tf.MarginRight = 4; tf.MarginTop = tf.MarginBottom = 0; tf.VerticalAnchor = 3
    tr = tf.TextRange; tr.Text = text; tr.Font.Size = size; tr.Font.Bold = -1; tr.Font.Color.RGB = 0xFFFFFF
    tr.ParagraphFormat.Alignment = {"l": 1, "c": 2, "r": 3}[align]


lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
try:
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    if VID:
        VID.start()
        card("Seven squares in, their sextic out",
             "PowerPoint + Microsoft Graph. Seven squares whose sides are the coefficients b0..b6 of a sextic "
             "P(s) become seven data values, and Graph's order-6 trendline then draws P, stretched and shifted by "
             "known rational amounts. The last step undoes the stretch and shift by mouse, leaving the graph of P "
             "itself, measured in unit squares.\n"
             "Nothing is typed and no press has to hit an exact pixel: every length enters by a snap or by a "
             "resize that stops at the screen edge.\n"
             "Mouse actions are real. Menu picks and checkboxes are applied by script and named in the captions. "
             "Shapes whose size is a constructible combination of lengths already on the slide are created by "
             "script (the agreed shortcut); the mouse places every one of them.", 12)
    px, py = N.pxf(win)
    kx = (px(500) - px(100)) / 400.0
    ptx = lambda X: 100 + (X - px(100)) / kx
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")

    # 1. edge rectangle, drawn first
    say("1 · Setup: the edge rectangle", "Snap To Shapes on, Snap To Grid off; the window runs past the right screen "
        "edge. Draw a narrow rectangle and drag its right side handle far past the screen edge: it stops at the edge. "
        "That side, R, is the fixed reference for every length.")
    rect = lab.s.Shapes.AddShape(1, ptx(SW - 40), 20, 12, 30); rect.Fill.ForeColor.RGB = 0x00C000   # narrow: its left side stays clear of chart edges
    H.focus(); rect.Select(); time.sleep(0.8)
    hx, hy = px(rect.Left + rect.Width), py(rect.Top + rect.Height / 2)
    ej = (JR.randint(-4, 4), JR.randint(-4, 4)) if JIT is not None else (0, 0)
    out["edge_press_offset"] = ej
    H.gdrag(hx + ej[0], hy + ej[1], SW + 300, hy + ej[1], steps=60)
    R = rect.Left + rect.Width
    out["edge"] = dict(R=R, px=px(R)); save()
    # R need not be at the screen edge: it is only a reference line, and it cancels (c absorbs R - E, where E is
    # Graph's own edge stop). The press and drag speed can leave it short of the edge (the view may autoscroll),
    # so record it. What must hold is that the view does not move between clamps: checked at every clamp.
    out["edge"]["at_screen_edge"] = abs(px(R) - (SW - 1)) <= 1
    VIEW0 = (px(0), win.View.Zoom); out["view0"] = VIEW0       # horizontal only: in-place activation scrolls vertically
    H.esc(); say(None, None, f"R at screen px {px(R)}"); time.sleep(1.5 if VID else 0)

    if SQUARES:   # input slide (shortcut shapes): unit square, then the seven coefficient squares
        s2 = lab.p.Slides.Add(2, 12)
        q = s2.Shapes.AddShape(1, 30, 30, UNIT, UNIT); q.Fill.ForeColor.RGB = 0x808080; q.Name = "unit"
        x_ = 30 + UNIT + 20
        for i, b in enumerate(B_IN):
            a = abs(b) * UNIT
            q = s2.Shapes.AddShape(1, x_, 30, a, a); q.Name = f"b{i}"
            q.Fill.ForeColor.RGB = 0xC07000 if b >= 0 else 0x3030D0                      # blue +, red -
            label(q, f"b{i}", "c", 14)
            x_ += a + 12
        label(s2.Shapes("unit"), "unit", "c", 14)
        if VID:
            say("Input: the coefficient squares (slide 2)", "A unit square and seven squares of side |b0| ... |b6|, "
                "blue for +, red for -: b = √2/2, -π/3, √3/2, 2^(1/3), -e/2, -(1+√5)/4, (ln 5)/2. They are the coefficients "
                "of P(s) = Σ b_i s^i, with s = (x - 4)/3 running over [-1, 1] across the seven categories.")
            win.View.GotoSlide(2); time.sleep(7)
        win.View.GotoSlide(1); time.sleep(0.5)
        # shortcut arithmetic on the square sides (relative to the unit square): values at the nodes
        u_ = s2.Shapes("unit").Width
        b_rel = [(1 if s2.Shapes(f"b{i}").Fill.ForeColor.RGB == 0xC07000 else -1) * s2.Shapes(f"b{i}").Width / u_
                 for i in range(7)]
        T = [sum(bi * ((k - 4) / 3) ** i for i, bi in enumerate(b_rel)) for k in range(1, 8)]
        lo_p, hi_p = min(T), max(T)
        ALPHA = float(Fraction(0.19 / (hi_p - lo_p)).limit_denominator(64))   # any rationals that land in range
        BETA = float(Fraction(0.205 - ALPHA * lo_p).limit_denominator(256))
        out.update(squares=dict(unit=u_, b=b_rel, b_in=B_IN), targets=T, alpha=ALPHA, beta=BETA); save()

    # 2. chart with sample data; East extended to 7 points by datasheet copy/paste (mouse)
    say("1 · Setup: the chart and seven data points", "Insert > Object > Microsoft Graph Chart (sample data). In the "
        "datasheet: select East's 1st-3rd Qtr, Copy, click the first empty column, Paste. East now has 7 values, "
        "and nothing was typed.")
    sh = lab.s.Shapes.AddOLEObject(Left=ptx(1000), Top=90, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; ds = ch.Application.DataSheet
    H.focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); H.focus()
    dsw = []
    def cbk(h, _):
        if win32gui.GetWindowText(h).endswith("Datasheet") and win32gui.IsWindowVisible(h): dsw.append(h)
    for _ in range(5):
        win32gui.EnumWindows(cbk, None)
        try: win32gui.EnumChildWindows(hw, cbk, None)
        except Exception: pass
        if dsw: break
        time.sleep(1.0)
    dl, dt, _, _ = win32gui.GetWindowRect(dsw[0])
    wl = win32gui.GetWindowRect(hw)[0]
    H.gdrag(dl + 167, dt + 76, dl + 303, dt + 76, steps=20); time.sleep(0.8)   # East, 1st-3rd Qtr
    H.gclick(wl + 298, 63); time.sleep(1.0)                                     # Copy
    H.gclick(dl + 440, dt + 76); time.sleep(0.8)                                # first empty column
    H.gclick(wl + 322, 63); time.sleep(1.5)                                     # Paste
    east = [ds.Cells(2, c).Value for c in range(2, 9)]
    out["east_sample"] = east; save()
    if any(v is None for v in east): raise RuntimeError(f"datasheet paste failed: {east}")
    H.hide_datasheets(); H.esc(); H.esc()
    say("1 · Setup: chart options (menu picks, applied by script)", "Chart Type: Bar. Legend on; Format Chart Area > "
        "Font: Auto scale off, so the legend stays 92 pt wide. Tick labels: None. Value axis Scale: untick Auto, so "
        "it stays at 0 to 100.")
    ch.ChartType = 57; N.put(ch, "HasLegend", True); N.put(N.g(ch, "ChartArea"), "AutoScaleFont", False)
    for a_ in (1, 2): N.put(N.g(ch, "Axes", a_), "TickLabelPosition", -4142)
    ax = N.g(ch, "Axes", 2)
    def freeze():
        lo_, hi_ = N.g(ax, "MinimumScale"), N.g(ax, "MaximumScale")
        N.put(ax, "MinimumScale", lo_); N.put(ax, "MaximumScale", hi_); return lo_, hi_
    def auto():
        N.put(ax, "MinimumScaleIsAuto", True); N.put(ax, "MaximumScaleIsAuto", True)
    col_e = int(N.g(N.g(N.g(ch, "SeriesCollection", 1), "Interior"), "Color"))
    col_w = int(N.g(N.g(N.g(ch, "SeriesCollection", 2), "Interior"), "Color"))
    out["axis_c"] = freeze(); N.refresh(sh); save()
    t_start = time.time()

    def snap_move(S, side, x_target, tag):
        """Drag S (by a point 30 pt in from its left) until side 'L'/'R' snaps onto x_target."""
        tries = []
        for attempt in range(8):             # after 5 tries, finer aims: another edge can sit within ~1 pt
            H.focus(); gx, gy = px(S.Left + 30), py(S.Top + S.Height / 2)
            H.gclick(gx, gy); N.W(1.0, 0.4)
            xs = S.Left if side == "L" else S.Left + S.Width
            miss = random.choice([-3, -2, 2, 3]) if attempt < 5 else (0, -1, 1)[attempt - 5]
            N.drag(gx, gy, gx + px(x_target) - px(xs) + miss, gy, steps=60, dwell=0.5); N.W(1.0, 0.4); H.esc()
            got = S.Left if side == "L" else S.Left + S.Width
            tries.append(dict(miss=miss, got=got))
            if abs(got - x_target) < 1e-3: return tries
        near = []
        for z in lab.s.Shapes:
            for k_, v_ in (("L", z.Left), ("R", z.Left + z.Width), ("C", z.Left + z.Width / 2)):
                for t_ in tries:
                    for e_, w_ in (("R", t_["got"]), ("L", t_["got"] - S.Width)):
                        if abs(v_ - w_) < 3: near.append((z.Name, z.Type, z.Visible, k_, v_, "G" + e_, w_))
        out.setdefault("snap_fail_debug", {})[tag] = dict(S=(S.Left, S.Width), target=x_target, near=sorted(set(near)))
        save()
        raise RuntimeError(f"{tag}: move did not snap to {x_target}: {tries}")

    def snap_resize(S, side, x_target, tag, misses=(-2, 2), alts=()):
        """Drag S's left/right middle handle until that side snaps onto x_target (f5_nt_resizesnap.json)."""
        tries = []
        for attempt in range(5):
            H.focus(); S.Select(); time.sleep(0.3)
            xs = S.Left if side == "L" else S.Left + S.Width
            other = S.Left + S.Width if side == "L" else S.Left
            yh = py(S.Top + S.Height / 2); miss = random.choice(misses)
            N.drag(px(xs), yh, px(x_target) + miss, yh, steps=60, dwell=0.5); N.W(1.0, 0.4); H.esc()
            got = S.Left if side == "L" else S.Left + S.Width
            if abs((S.Left + S.Width if side == "L" else S.Left) - other) > 1e-3:
                raise RuntimeError(f"{tag}: the drag moved the shape instead of resizing it")
            hit = [("edge", a) for a in (x_target, *alts) if abs(got - a) < 1e-3]
            if not hit and abs(got - x_target) < 0.5:       # equal-size snap: S's width = another shape's width
                ws = [z.Width for z in lab.s.Shapes if z.Name != S.Name]
                hit = [("size", w) for w in ws if abs(S.Width - w) < 1e-3]
            tries.append(dict(miss=miss, got=got, onto=hit[0] if hit else None))
            if hit: return tries
        dbg = []
        for z in lab.s.Shapes:
            for k_, v_ in (("L", z.Left), ("R", z.Left + z.Width), ("W", z.Width)):
                if any(abs(v_ - t_["got"]) < 1.0 for t_ in tries) or (k_ == "W" and abs(v_ - S.Width) < 1.0):
                    dbg.append((z.Name, z.Type, k_, v_, z.Top, z.Height))
        out.setdefault("snap_fail_debug", {})[tag] = dict(S=(S.Left, S.Width), near=dbg); save()
        raise RuntimeError(f"{tag}: resize did not snap to {x_target} (or {alts}): {tries}")

    CUR = {"t": ""}

    def place_helper(D, name="", why=""):
        """Shortcut shape of width D, created at an arbitrary spot; the mouse snaps its right side onto R."""
        x0 = R - D - random.uniform(25, 60)
        helper = lab.s.Shapes.AddShape(1, x0, 56, D, 24); helper.Fill.ForeColor.RGB = 0xC08000
        label(helper, name)
        say(CUR["t"] + ": place the helper", why + " Drag the helper right until its right side snaps onto the edge "
            "rectangle's side R: its left side, where the chart will go, is then exactly D from the screen edge.",
            f"D = {D:.2f} pt")
        tries = []
        for attempt in range(5):
            H.focus(); gx, gy = px(helper.Left + 30), py(helper.Top + 12)
            H.gclick(gx, gy); N.W(1.0, 0.4)
            miss = random.choice([-3, -2, 2, 3])
            dx = px(R) - px(helper.Left + helper.Width) + miss
            N.drag(gx, gy, gx + dx, gy, steps=60, dwell=0.5); N.W(1.0, 0.4); H.esc()
            tries.append(dict(miss=miss, right=helper.Left + helper.Width, top=helper.Top))
            if abs(helper.Left + helper.Width - R) < 1e-3: return helper, tries
        raise RuntimeError(f"helper did not snap to R={R}: {tries}")

    def clamp(cat, D, tag, keep=False, name="", why=""):
        say(CUR["t"] + ": make room", "Open the chart in place and drag its border in, so the chart can be moved.")
        N.activate(sh); N.inplace_resize(px(sh.Left) + 330); H.esc(); H.esc()
        helper, htries = place_helper(D, name, why)
        L = helper.Left
        if not N.FAST: H.refresh(sh)
        snapped, tries = False, []
        say(CUR["t"] + ": snap the chart", "Drag the chart until its left side snaps onto the helper's left side. A miss "
            "of a few pixels doesn't matter: the snap corrects it.", f"D = {D:.2f} pt")
        for attempt in range(4):
            H.focus(); gx, gy = px(sh.Left + 40), py(sh.Top + 40)
            H.gclick(gx, gy); N.W(1.0, 0.4)
            miss = random.choice([-3, -2, 2, 3]); jx, jy = random.randint(-15, 15), random.randint(-15, 15)
            dx = px(L) - px(sh.Left) + miss
            N.drag(gx + jx, gy + jy, gx + jx + dx, gy + jy, steps=60, dwell=0.5); N.W(1.0, 0.4)
            tries.append(dict(miss=miss, left=sh.Left)); H.esc()
            if abs(sh.Left - L) < 1e-3: snapped = True; break
        if not snapped: raise RuntimeError(f"{tag}: chart did not snap to helper at {L}: {tries}")
        say(CUR["t"] + ": push the border to the edge", "Double-click the chart and drag the hatched border's right "
            "handle far past the screen edge. It stops at the edge, so the chart's width is now set by D alone.",
            f"D = {D:.2f} pt")
        if AUDIT and tag == "cal":            # the real chart state: push again and again from spread presses
            aud = out.setdefault("audit", {"push": [], "drag": []})
            for dx, dy in [(0, 0), (1, 1), (0, 1), (1, 0), (.5, .5), (0, .5), (1, .5), (.5, 0), (.5, 1)]:   # corners, sides, centre
                N.activate(sh); N.inplace_resize(px(sh.Left) + 330); H.esc(); H.esc()
                N.activate(sh); rr = N.inplace_resize(SW + 300, jit=(dx, dy))
                aud["push"].append(dict(dx=dx, dy=dy, press=rr["press"], handle=rr["handle"], graph=rr.get("GRAPH:"), graph9=rr.get("GRAPH9"),
                                        CA=N.g(N.g(ch, "ChartArea"), "Width"), IW=N.g(N.g(ch, "PlotArea"), "InsideWidth")))
                aud["push"][-1]["chart_left_moved"] = abs(sh.Left - L) > 1e-3
                print("audit push", aud["push"][-1], flush=True); H.esc(); H.esc(); save()
                if abs(sh.Left - L) > 1e-3: raise RuntimeError(f"audit push {dx, dy} moved the chart: {sh.Left} vs {L}")
        N.activate(sh)
        pjk = pj(); r1 = N.inplace_resize(SW + 300, jit=pjk)
        before = ds.Cells(2, cat + 1).Value
        if AUDIT and tag == "cal":            # drags from spread presses and releases; value reset by COM between
            for dx, dy, f, xr in [(0, 0, .5, SW + 300), (-3, 0, .3, SW + 20), (-2, 2, .7, SW + 1200), (-1, -2, .2, SW + 300),
                                  (1, 0, .8, SW + 300), (2, -1, .5, SW + 20), (0, 2, .4, SW + 1200), (-3, -2, .6, SW + 300)]:
                bb = N.bar_drag(7 - cat, xr, jit=(dx, dy, f)); st = ds.Cells(2, cat + 1).Value
                aud["drag"].append(dict(dx=dx, dy=dy, f=f, release=xr, press=bb["press"], select_x=bb["select_x"],
                                        stored=st, changed=st != before, IW=N.g(N.g(ch, "PlotArea"), "InsideWidth")))
                print("audit drag", aud["drag"][-1], flush=True); save()
                ds.Cells(2, cat + 1).Value = before; H.esc(); H.esc(); N.activate(sh)
        say(CUR["t"] + f": drag bar {cat} off the chart", "Click the bar, click it again, click its end; drag far "
            "right and release anywhere past the chart. Graph stores a fixed clamp value: hi x (1 + m/(D - c)).",
            f"D = {D:.2f} pt")
        bjk = bj(); b = N.bar_drag(7 - cat, SW + 300, jit=bjk)
        for redo in range(2):                 # a drag Graph missed leaves the bar where it was: do it again
            if ds.Cells(2, cat + 1).Value != before: break
            H.esc(); H.esc(); N.activate(sh); N.inplace_resize(SW + 300, jit=pjk); b = N.bar_drag(7 - cat, SW + 300, jit=bjk)
            out.setdefault("bar_redos", []).append(tag)
        view = (px(0), win.View.Zoom)
        if view != VIEW0: raise RuntimeError(f"{tag}: the view moved: {view} vs {VIEW0}")
        rec = dict(tag=tag, cat=cat, view=view, view_y=py(0), D=D, L=L, push_handle=r1.get("handle"), D_built=R - L, helper_tries=htries, snap_tries=tries, graph=r1["GRAPH:"], frame_w=sh.Width,
                   push_press=r1["press"], push_jit=pjk, bar_press=b["press"], bar_jit=bjk,
                   CA=N.g(N.g(ch, "ChartArea"), "Width"), IW=N.g(N.g(ch, "PlotArea"), "InsideWidth"),
                   stored=ds.Cells(2, cat + 1).Value)
        say(None, None, f"stored {rec['stored']}"); time.sleep(1.5 if VID else 0)
        H.esc(); H.esc()
        if keep: rec["helper"] = helper
        else: helper.Delete()
        out["clamps"].append({k: v for k, v in rec.items() if k != "helper"}); save(); print(rec, flush=True)
        return rec

    def bake_bars(tag, horizontal=True):
        for attempt in range(3):
            N.refresh(sh)
            size, parts, info = H.bake(lab, sh)
            thr = 9 if horizontal else 3                     # columns can be ~8 pt wide
            big = lambda d: d["fill"] and d["W"] > thr and d["H"] > thr
            cand = [d for d in info if big(d) and d["rgb"] in (col_e, col_w)]
            if cand:                                       # bars share the axis line; legend keys do not
                if horizontal:
                    x0 = min(d["L"] for d in cand); cand = [d for d in cand if abs(d["L"] - x0) < 1.5]
                else:
                    y0 = max(d["T"] + d["H"] for d in cand); cand = [d for d in cand if abs(d["T"] + d["H"] - y0) < 1.5]
            east = [d for d in cand if d["rgb"] == col_e]; west = [d for d in cand if d["rgb"] == col_w]
            if len(east) == 7 and west: break
            out.setdefault("bake_retries", []).append(dict(tag=tag, n_east=len(east), n_west=len(west), n=len(info)))
            for p in parts:
                try: p.Delete()
                except Exception: pass
        else: raise RuntimeError(f"bake {tag}: found {len(east)} East bars")
        key = (lambda d: -d["T"]) if horizontal else (lambda d: d["L"])     # category 1 first
        east.sort(key=key); west.sort(key=key)
        ln = (lambda d: d["W"]) if horizontal else (lambda d: d["H"])
        res = dict(east=[ln(d) for d in east], ref=ln(west[0]) if west else None, n_parts=len(parts))
        if horizontal and east:
            x0 = min(d["L"] for d in east)
            lines = [d for d in info if not d["fill"] and d["W"] < 0.6 and d["H"] > 20]
            hmax = max((d["H"] for d in lines), default=0)
            vl = [d["L"] for d in lines if d["H"] > 0.8 * hmax]                    # gridlines span the plot
            res["IW_grid"] = (max(vl) - x0) if vl else None
        out.setdefault("bakes", {})[tag] = res; save()
        return res, parts, info

    def drop(parts):
        for p in parts:
            try: p.Delete()
            except Exception: pass

    # 3. calibration by mouse: one clamp, one bake, segments M (= m) and C (= c) snapped onto its edges
    D_cal = CAL_UNITS * UNIT                                   # shortcut: 7 unit squares
    CUR["t"] = "2 · Calibration"
    crec = clamp(CAL_CAT, D_cal, "cal", keep=True, name="helper  D_cal = 7 units",
                 why="Calibration helper: width D_cal = 7 unit squares. Any width from 360 to 700 pt would do: this "
                     "clamp is only a sample to measure c and m from, and D_cal cancels out of c.")
    hcal = crec["helper"]
    say("2 · Calibration: bake", "Copy the chart, Paste Special > Picture (Enhanced Metafile), Ungroup (applied by "
        "script). The bake is at slide scale and its bars are not clipped, so c and m can be caught on its edges.")
    bc, parts, info = bake_bars("cal_frozen")
    bars = [d for d in info if d["fill"] and d["rgb"] == col_e and d["W"] > 9 and d["H"] > 9]
    x_a = min(d["L"] for d in bars)
    bars = sorted([d for d in bars if abs(d["L"] - x_a) < 1.5], key=lambda d: -d["T"])   # category 1 first
    x_e = bars[CAL_CAT - 1]["L"] + bars[CAL_CAT - 1]["W"]
    lines = [d for d in info if not d["fill"] and d["W"] < 0.6 and d["H"] > 20]
    hmax = max(d["H"] for d in lines); x_b = max(d["L"] for d in lines if d["H"] > 0.8 * hmax)
    ybot = max(d["T"] + d["H"] for d in info)
    edges = sorted({e for d in info for e in (d["L"], d["L"] + d["W"])})
    near = lambda x: tuple(e for e in edges if 0 < abs(e - x) < 0.5)   # same line to within a pixel
    # The live chart under the bake stops resize handles snapping (f5_nt_resizesnap2.json); its height on the
    # slide plays no part, so it is moved down out of the way and back. Segments go in the strip above.
    sh.Visible = 0                                      # Selection Pane eye: hidden shapes do not snap
    say("2 · Calibration: rectangle G", "Hide the live chart (Selection Pane eye). Make rectangle G and drag its side "
        "handles until its left side snaps onto the axis and its right side onto the last gridline: |G| = plot width.")
    for q_ in parts: q_.Top = q_.Top + 40               # the whole bake, rigidly, to free a strip above it
    x_a, x_b, x_e = x_a, x_b, x_e                       # horizontal positions unchanged
    seg = {}
    G = lab.s.Shapes.AddShape(1, x_a + 20, 92, 80, 26); G.Fill.ForeColor.RGB = 0x20B0B0; label(G, "G")
    seg["G_L"] = snap_resize(G, "L", x_a, "G left", alts=near(x_a))
    seg["G_R"] = snap_resize(G, "R", x_b, "G right", alts=near(x_b))
    label(G, "G = plot width")
    say("2 · Calibration: slide G to R", "Drag G until its right side snaps onto R. The gap between the helper's left "
        "side and G is now D_cal - plot width, which is c.")
    seg["G_move"] = snap_move(G, "R", R, "G to R")
    say("2 · Calibration: rectangle C", "Make rectangle C: left side snapped onto the helper's left side, right side "
        "onto G's left side. |C| = c.")
    C = lab.s.Shapes.AddShape(1, hcal.Left + 15, 92, 40, 26); C.Fill.ForeColor.RGB = 0x9050D0; label(C, "C")
    seg["C_L"] = snap_resize(C, "L", hcal.Left, "C left", alts=near(hcal.Left))              # the calibration helper's left = L
    seg["C_R"] = snap_resize(C, "R", G.Left, "C right")
    hcal.Delete()
    label(C, "C = c")
    say("2 · Calibration: rectangle M", "Make rectangle M: left side snapped onto the last gridline, right side onto "
        "the clamped bar's end. |M| = m, the clamp's overshoot past the plot.")
    M = lab.s.Shapes.AddShape(1, x_b + 15, 56, 40, 24); M.Fill.ForeColor.RGB = 0x2090F0; label(M, "M", "c")
    seg["M_L"] = snap_resize(M, "L", x_b, "M left", alts=near(x_b))
    seg["M_R"] = snap_resize(M, "R", x_e, "M right", misses=(1, 2), alts=near(x_e))
    # (aimed from outside: the legend box's right edge is 2 px inside the bar end, R about 9 px outside)
    label(M, "M = m", "c")
    say(None, None, f"m = {M.Width:.2f} pt   c = {C.Width:.2f} pt"); time.sleep(3 if VID else 0)
    sh.Visible = -1
    m_, c_ = M.Width, C.Width                    # stand-in for the shortcut: shapes built from |M| and |C|
    hi_c = out["axis_c"][1]
    out["cal"] = dict(D_cal=D_cal, G_left=G.Left - (R - (x_b - x_a)), x_axis=x_a, x_grid=x_b, x_end=x_e, IW_bake=x_b - x_a, IW_com=crec["IW"],
                      m=m_, c=c_, snaps=seg, stored=crec["stored"],
                      r_from_segments=m_ / (D_cal - c_), r_stored_check=crec["stored"] / hi_c - 1)
    out["fit"] = dict(c=c_, m=m_)
    drop(parts); G.Delete()
    for S_ in (M, C): S_.Delete()                   # widths recorded; even hidden, their edges attract snaps
    save(); print("calibration", out["cal"], flush=True)

    # 4. targets, axis frozen at its new automatic bounds
    # Auto, then freeze again: the calibration bar (> old max) must not be clipped, or its end cannot be
    # grabbed for its own target. c and m are lengths on the slide and do not depend on the axis top.
    auto(); time.sleep(0.3); out["axis_t"] = freeze(); N.refresh(sh)
    U = [ALPHA * t + BETA for t in T]
    Dk = [c_ + m_ / u for u in U]
    out["U"], out["Dk"] = U, Dk; save()
    out["targets"], out["alpha"], out["beta"] = T, ALPHA, BETA
    if min(Dk) < 360 or max(Dk) > 700: raise RuntimeError(f"distances out of range: {Dk}")
    say("3 · The seven values", "Tick and untick Auto on the value axis (it refreezes at 0 to 150). For each k: helper "
        "width D_k = |C| + |M|/u_k with u_k = α P((k-4)/3) + β, α = %s, β = %s (shortcut shapes), then the same four "
        "moves. Graph stores hi x (1 + u_k)." % (Fraction(ALPHA).limit_denominator(1000), Fraction(BETA).limit_denominator(1000)))
    time.sleep(4 if VID else 0)
    for k in range(7):
        CUR["t"] = f"3 · Value {k + 1} of 7"
        if k == 1: speed(3)
        clamp(k + 1, Dk[k], f"t{k + 1}", name=f"helper  D{k + 1} = c + m/u{k + 1}",
              why=f"Helper {k + 1}: width D{k + 1} = |C| + |M|/u{k + 1}, made from rectangles C and M and the squares, "
                  f"so that Graph stores hi x (1 + u{k + 1}).")
    speed(1)
    bt, parts, _ = bake_bars("t_frozen"); drop(parts)
    IWt = bt["IW_grid"]
    out["IW_t_bake"] = IWt
    hi_t = out["axis_t"][1]
    S = [ds.Cells(2, c).Value for c in range(2, 9)]
    out["stored"] = S
    out["stored_ratio_minus1_vs_u"] = [(s / hi_t - 1, u) for s, u in zip(S, U)]
    save()

    # 5. trendline, bake, read off
    say("4 · Read the sextic", "Tick Auto on the value axis, Chart Type: Column, value axis tick labels on, Add "
        "Trendline > Polynomial, order 6, on East (applied by script). The trendline is hi(1 + β + α P((x - 4)/3)): P "
        "itself, stretched and shifted by known amounts.")
    auto(); ch.ChartType = 51
    N.put(N.g(ch, "Axes", 2), "TickLabelPosition", 4)            # next to axis: the gridline values show
    s1 = N.g(ch, "SeriesCollection", 1)
    tl = N.g(N.g(s1, "Trendlines"), "Add", 3, 6)
    N.refresh(sh); time.sleep(5 if VID else 0)
    out["axis_final"] = (N.g(ax, "MinimumScale"), N.g(ax, "MaximumScale"), N.g(ax, "MajorUnit")); save()
    bf, parts, info = bake_bars("final", horizontal=False)
    for i, p in enumerate(parts): p.Name = f"P{i}"
    lab.p.SaveCopyAs(lab.tmp); out["slide_copy"] = lab.tmp; save()
    xml = zipfile.ZipFile(lab.tmp).read("ppt/slides/slide1.xml").decode()
    geo = {}
    for mm in re.finditer(r"<p:sp>.*?</p:sp>", xml, re.S):
        nm = re.search(r'name="([^"]+)"', mm.group(0)).group(1)
        if nm.startswith("P") and "<a:custGeom>" in mm.group(0):
            subs = _parse_geom(mm.group(0))
            if subs: geo[nm] = np.vstack([nodes(sb) for sb in subs])
    tn = max(geo, key=lambda k: len(geo[k])); TR = geo[tn]
    cand = [d for d in info if d["fill"] and d["W"] > 3 and d["H"] > 3 and d["rgb"] in (col_e, col_w)]
    y0b = max(d["T"] + d["H"] for d in cand); cand = [d for d in cand if abs(d["T"] + d["H"] - y0b) < 1.5]
    cols = sorted([d for d in cand if d["rgb"] == col_e], key=lambda d: d["L"])
    refc = sorted([d for d in cand if d["rgb"] == col_w], key=lambda d: d["L"])[0]
    base = refc["T"] + refc["H"]
    xc = np.array([d["L"] + d["W"] / 2 for d in cols])
    kxs, bxs = np.polyfit(np.arange(1, 8), xc, 1)
    # V/hi_t of a height h in the final bake: the 7 East bars appear in both the frozen bake (length/IW_t =
    # V/hi_t) and the final one (height), so their ratio converts; averaged over the 7.
    K = float(np.mean([(bt["east"][k] / IWt) / bf["east"][k] for k in range(7)]))
    out["K_spread"] = float(np.std([(bt["east"][k] / IWt) / bf["east"][k] for k in range(7)]) / K)
    to_t = lambda y: (((base - y) * K) - 1 - BETA) / ALPHA
    xs = (TR[:, 0] - bxs) / kxs; ts = np.array([to_t(y) for y in TR[:, 1]])
    out["curve_at_nodes"] = [float(np.interp(k, xs, ts)) for k in range(1, 8)] if np.all(np.diff(xs) > 0) else None
    cT = H.lagrange(list(range(1, 8)), [H.Fr(v) for v in T])
    ex = sorted(r.real for r in np.roots(np.array([float(x) for x in cT]) - np.r_[np.zeros(6), 4.0])
                if abs(r.imag) < 1e-9 and 1 <= r.real <= 7)
    cr = [x0 + (4 - t0) * (x1 - x0) / (t1 - t0) for x0, t0, x1, t1 in zip(xs[:-1], ts[:-1], xs[1:], ts[1:])
          if (t0 - 4) * (t1 - 4) <= 0 and t0 != t1]
    tS = [((s / hi_t) - 1 - BETA) / ALPHA for s in S]
    cS = H.lagrange(list(range(1, 8)), [H.Fr(v) for v in tS])
    exS = sorted(r.real for r in np.roots(np.array([float(x) for x in cS]) - np.r_[np.zeros(6), 4.0])
                 if abs(r.imag) < 1e-9 and 1 <= r.real <= 7)
    out["seconds_after_setup"] = time.time() - t_start
    out.update(trend_nodes=len(TR), baked_crossings=cr, exact_crossings=ex, stored_t=tS, stored_crossings=exS)
    save()
    print("stored t", tS, "\nbaked crossings", cr, "exact", ex, "stored-interpolant", exS, flush=True)
    from f5_nt_readoff import readoff
    tgt = (lambda x: sum(bi * ((x - 4) / 3) ** i for i, bi in enumerate(out["squares"]["b"]))) if SQUARES else \
          (lambda x, cc=[float(v) for v in cT]: float(np.polyval(cc, x)))
    out["readoff"] = readoff(lab.tmp, out, level=float(np.mean(T)), target=tgt); save()
    print("readoff", {k: v for k, v in out["readoff"].items() if k != "curve_xy"}, flush=True)
    if SQUARES:   # 6. take the trendline out as the graph of P, by mouse (_f5_extract.py)
        from _f5_extract import extract
        ex_ = extract(lab, lab.s, s2, px, py, parts, sh, hi=hi_t, alpha=Fraction(ALPHA).limit_denominator(1000),
                      beta=Fraction(BETA).limit_denominator(1000), vmax=out["axis_final"][1], b=out["squares"]["b"],
                      U=out["squares"]["unit"], out=out, save=save, say=say, label=label,
                      pause=lambda s_: time.sleep(s_ if VID else 0), tmp=lab.tmp.replace(".pptx", "_extract.pptx"))
        out["seconds_after_setup_with_extract"] = time.time() - t_start; save()
        print("extract", {k: v for k, v in ex_.items() if k != "curve_su"}, flush=True)
    if VID:
        ro = out["readoff"]; ex_ = out.get("extract", {})
        card("Result", "Stored values, mapped back, against the squares' sextic P((k - 4)/3):\n" + "\n".join(
            f"k = {k + 1}:  {tS[k]:.4f}  vs  {T[k]:.4f}   (error {tS[k] - T[k]:+.4f})" for k in range(7)) +
             f"\nBaked trendline vs P(s): max {ro['max_dev_vs_target']:.3f}, rms {ro['rms_dev_vs_target']:.4f}, "
             f"on a range of {ro['target_range']:.2f}. Graph rounds stored values to 0.1, which allows about ±0.002." +
             (f"\nExtracted graph, in unit squares: s from {ex_['s_range'][0]:.4f} to {ex_['s_range'][1]:.4f}; vs P(s): max "
              f"{ex_['max_dev_units']:.3f}, rms {ex_['rms_dev_units']:.4f}. At s = 0 the curve is at "
              f"{ex_['P0_curve']:.4f}; square b0 is {ex_['b0_square']:.4f}." if "max_dev_units" in ex_ else ""), 14)
finally:
    save()
    if VID:
        try:
            VID.stop()
            import subprocess                     # captions are drawn by f5_video_render.py; edit and re-render
            subprocess.run([sys.executable, "f5_video_render.py", PYLIB, VRAW,
                            VRAW.rsplit(".", 1)[0] + ".captions.json", VOUT], check=False)
        except Exception as e: print("video", e)
    try: H.esc()
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
