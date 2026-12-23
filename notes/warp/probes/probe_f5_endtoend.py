"""Batch 2, F5 end to end: a sextic with irrational (P) coefficients, drawn by screen-locked Graph drags.

Display at 100 % scaling. PowerPoint is moved so its canvas crosses the right screen edge (x = SW - 1).
1. Edge: a PowerPoint rectangle's right handle is dragged past the screen; the cursor stops on the last
   column, so the rectangle's right side R is the screen edge in slide points (the deck's first step).
2. Calibrate: a fixed-layout Graph bar chart (horizontal bars, no tick labels, fixed plot area, axis 0-6)
   is baked (Paste Special EMF + Ungroup); the baked bar ends give the slide position of each level,
   off(v) = a + b v from the chart's left edge.
3. For each target v_k (built from sqrt 2, sqrt 3, cbrt 2, pi): move the chart so level v_k sits on R
   (set by COM here, standing in for snapping the chart to the rectangle), activate Graph in place, select
   bar k as a point and drag its end past the screen edge (clamped). Read the stored value.
   A red marker shape checks that activation does not move the view sideways.
4. Switch to columns, add an order-6 trendline, read its equation (15 digits), bake, and read the
   crossings of the baked curve with y = 4.
Every click and drag is guarded (PowerPoint in front, press point over PowerPoint).

Usage: py probe_f5_endtoend.py -> f5_endtoend.json, screenshots %TEMP%\\svgfill\\f5_e2e_*.png
"""
import ctypes, json, math, os, re, time, zipfile
ctypes.windll.shcore.SetProcessDpiAwareness(2)
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
from scipy import ndimage
import win32gui, win32con
import win32com.client as wc
from PIL import ImageGrab
from pywinauto import Desktop
from warplab import Lab, _parse_geom, nodes
import probe_svgfill as P
from _f5_common import getm
from _f5_drag import drag, click

u = ctypes.windll.user32
SW, SH = u.GetSystemMetrics(0), u.GetSystemMetrics(1)
r2, r3, c2 = math.sqrt(2), math.sqrt(3), 2 ** (1 / 3)
V = [2 + r2 / 2, math.pi, 2 + r3, 4 + c2 / 4, 3 * r3, 4 + r2, math.sqrt(30)]
V_NAMES = ["2+sqrt2/2", "pi", "2+sqrt3", "4+cbrt2/4", "3sqrt3", "4+sqrt2", "sqrt30"]
Y0 = [1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2]
X = list(range(1, 8))
COL = np.array([21, 96, 130])
CH_W, CH_H = 900.0, 260.0
out = dict(screen=(SW, SH), targets=dict(zip(V_NAMES, V)), y_start=Y0)
HWND = None


def put(o, name, v):
    oo = getattr(o, "_oleobj_", o); oo.Invoke(oo.GetIDsOfNames(name), 0, 4, 0, v)


def focus():
    fg = lambda: win32gui.GetAncestor(win32gui.GetForegroundWindow(), 2)
    if fg() != HWND:
        Desktop(backend="uia").window(handle=HWND).set_focus(); time.sleep(0.8)
    if fg() != HWND:
        raise RuntimeError(f"PowerPoint not in front: foreground is {win32gui.GetWindowText(fg())!r}")


def guard(x, y):
    focus()
    root = win32gui.GetAncestor(win32gui.WindowFromPoint((int(x), int(y))), 2)
    if root != HWND:
        raise RuntimeError(f"point {(x, y)} is over {win32gui.GetWindowText(root)!r}, not PowerPoint")


def gclick(x, y): guard(x, y); click(x, y)
def gdrag(x0, y0, x1, y1, **k): guard(x0, y0); drag(x0, y0, x1, y1, **k)


def esc():
    focus(); u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.6)


def hide_datasheets():
    hs = []
    def cb(h, _):
        if win32gui.GetWindowText(h).endswith("Datasheet") and win32gui.IsWindowVisible(h): hs.append(h)
    win32gui.EnumWindows(cb, None)
    try: win32gui.EnumChildWindows(HWND, cb, None)
    except Exception: pass
    for h in hs: win32gui.ShowWindow(h, win32con.SW_HIDE)
    return len(hs)


def grab(tag):
    img = ImageGrab.grab((0, 0, SW, SH)); img.save(os.path.join(P.OUT, f"f5_e2e_{tag}.png"))
    return np.asarray(img.convert("RGB")).astype(int)


def screen_bars(a):
    lab_, n = ndimage.label(np.abs(a - COL).max(2) <= 10)
    bs = []
    for i, sl in enumerate(ndimage.find_objects(lab_)):
        h, w = sl[0].stop - sl[0].start, sl[1].stop - sl[1].start
        if h >= 8 and w >= 6 and h < 80:
            bs.append(dict(left=sl[1].start, right=sl[1].stop - 1, top=sl[0].start, bottom=sl[0].stop - 1, h=h, w=w,
                           yc=(sl[0].start + sl[0].stop - 1) / 2))
    if bs:
        hm = np.median([b["h"] for b in bs]); bs = [b for b in bs if abs(b["h"] - hm) <= 4]
    return bs


def marker_px(a, x0, y0, r=120):
    """Top-left of the red marker, searched only within r px of its expected screen position."""
    X0, Y0_ = max(int(x0) - r, 0), max(int(y0) - r, 0)
    sub = a[Y0_:int(y0) + r, X0:int(x0) + r]
    m = (sub[..., 0] > 230) & (sub[..., 1] < 30) & (sub[..., 2] < 30)
    ys, xs = np.nonzero(m)
    return (int(X0 + xs.min()), int(Y0_ + ys.min())) if len(xs) else None


def lagrange(X, Y):
    n = len(X); A = [[Fr(x) ** k for k in range(n - 1, -1, -1)] for x in X]
    b = [Fr(y) if isinstance(y, Fr) else Fr(str(y)) for y in Y]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[p] = A[p], A[i]; b[i], b[p] = b[p], b[i]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i] / A[i][i]; A[r] = [a - f * c for a, c in zip(A[r], A[i])]; b[r] -= f * b[i]
    return [b[i] / A[i][i] for i in range(n)]


def flatten(sr):
    res = []
    for i in range(1, sr.Count + 1):
        s = sr.Item(i)
        if s.Type == 6:
            try: res += flatten(s.Ungroup())
            except Exception: res.append(s)
        else: res.append(s)
    return res


def bake(lab, sh):
    for k in range(6):
        try:
            sh.Copy(); time.sleep(0.6); pic = lab.s.Shapes.PasteSpecial(2)(1); break
        except Exception: time.sleep(0.8)
    else: raise RuntimeError("paste failed")
    pic.Left, pic.Top = sh.Left, sh.Top
    size = (pic.Width, pic.Height)
    parts = flatten(pic.Ungroup())
    info = []
    for p in parts:
        try: fv, rgb = p.Fill.Visible, p.Fill.ForeColor.RGB
        except Exception: fv, rgb = 0, None
        info.append(dict(shape=p, L=p.Left, T=p.Top, W=p.Width, H=p.Height, fill=bool(fv), rgb=rgb))
    return size, parts, info


def seven(info, horizontal):
    big = [d for d in info if d["fill"] and (d["H"] > 4 if horizontal else d["W"] > 4)]
    cnt = Counter(d["rgb"] for d in big)
    rgb = next((c for c, n in cnt.items() if n == 7), None)
    return [d for d in big if d["rgb"] == rgb]


def refresh(sh):
    focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); hide_datasheets(); esc(); esc(); time.sleep(0.8)


lab = Lab(visible=True)
try:
    win = lab.p.Windows(1); win.Activate()
    t = lab.p.Name.split(".")[0]
    HWND = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
    win32gui.ShowWindow(HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(HWND, 420, 0, 2500, SH, True); time.sleep(1.0)
    out["window"] = win32gui.GetWindowRect(HWND)
    focus()
    win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.8)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    kx = (px(500) - px(100)) / 400.0; ky = (py(500) - py(100)) / 400.0
    ptx = lambda X_: 100 + (X_ - px(100)) / kx; pty = lambda Y_: 100 + (Y_ - py(100)) / ky
    out["px_per_pt"] = (kx, ky)
    if abs(kx - 4 / 3) > 0.01: raise RuntimeError(f"display not at 100 % (px/pt {kx})")

    # chart, fixed layout
    sh = lab.s.Shapes.AddOLEObject(Left=ptx(760), Top=pty(330), ClassName="MSGraph.Chart.8")
    sh.Width, sh.Height = CH_W, CH_H; sh.Name = "GRAPH"
    ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
    ds.Cells.ClearContents(); ds.Cells(1, 2).Value = "y"
    for i, y in enumerate(Y0): ds.Cells(i + 2, 1).Value = i + 1; ds.Cells(i + 2, 2).Value = y
    app.PlotBy = 2; ch.ChartType = 57
    put(ch, "HasLegend", False)
    ax = getm(ch, "Axes", 2); put(ax, "MinimumScale", 0.0); put(ax, "MaximumScale", 6.0)
    for a_ in (1, 2): put(getm(ch, "Axes", a_), "TickLabelPosition", -4142)
    pa = getm(ch, "PlotArea")
    for k_, v_ in (("Left", 20.0), ("Top", 20.0), ("Width", 860.0), ("Height", 220.0)): put(pa, k_, v_)
    mk = lab.s.Shapes.AddShape(1, ptx(1100), pty(150), 20, 40); mk.Fill.ForeColor.RGB = 0x0000FF; mk.Line.Visible = 0
    mk.Name = "MARK"

    # 1. the edge
    rect = lab.s.Shapes.AddShape(1, ptx(1600), pty(200), 60, 40); rect.Name = "EDGE"
    rect.Fill.ForeColor.RGB = 0x00C000
    focus(); rect.Select(); time.sleep(0.6)
    hx, hy = px(rect.Left + rect.Width), py(rect.Top + rect.Height / 2)
    gdrag(hx, hy, SW + 300, hy, steps=60)
    R = rect.Left + rect.Width
    out["edge"] = dict(R_pt=R, cursor=win32gui.GetCursorPos(), R_px=px(R))
    print("edge R", R, "pt ->", px(R), "px; cursor", out["edge"]["cursor"], flush=True)
    esc()

    # 2. calibrate from a bake
    refresh(sh)
    size, parts, info = bake(lab, sh)
    out["bake_size"] = size
    bars = seven(info, horizontal=True)
    if len(bars) != 7: raise RuntimeError(f"calibration bake: {len(bars)} bars")
    bars.sort(key=lambda d: d["W"])                    # Y0 increasing, so by length
    right = np.array([d["L"] + d["W"] - sh.Left for d in bars]); left = np.array([d["L"] - sh.Left for d in bars])
    b_, a_ = np.polyfit(Y0, right, 1)
    out["calib"] = dict(a=a_, b=b_, resid=float(np.abs(a_ + b_ * np.array(Y0) - right).max()),
                        level0_from_left_edges=float(np.median(left)), bar_yc=[d["T"] + d["H"] / 2 - sh.Top for d in bars])
    bar_yc = out["calib"]["bar_yc"]                    # by category (bar k has Y0[k])
    print("calib", out["calib"], flush=True)
    for p in parts: p.Delete()

    # 3. drags
    mx, my = px(mk.Left), py(mk.Top)
    a0 = grab("normal"); m0 = marker_px(a0, mx, my); out["marker_normal"] = m0
    res = []
    for k in range(7):
        sh.Left = R - (a_ + b_ * V[k]); time.sleep(0.5)
        frame_right = px(sh.Left + sh.Width)
        if frame_right > out["window"][2] - 40: raise RuntimeError(f"chart frame right {frame_right} past the canvas")
        focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); nds = hide_datasheets(); time.sleep(0.5); focus()
        a1 = grab(f"in{k}"); m1 = marker_px(a1, mx, my, r=220)
        shift = (m1[0] - m0[0], m1[1] - m0[1]) if (m0 and m1) else None
        bs = screen_bars(a1)
        ye = py(sh.Top + bar_yc[k])                   # PointsToScreenPixels is live: already in-place coordinates
        if len(bs) != 7: raise RuntimeError(f"bar {k}: {len(bs)} bars on screen: {bs}")
        rank = sorted(range(7), key=lambda j: bar_yc[j]).index(k)       # position from the top
        b = sorted(bs, key=lambda b: b["yc"])[rank]
        if abs(b["yc"] - ye) > 6: raise RuntimeError(f"bar {k}: rank pick at y {b['yc']} but expected {ye}; shift {shift}")
        y_ = int(round(b["yc"])); xm = (b["left"] + b["right"]) // 2
        gclick(xm, y_); time.sleep(1.5); gclick(xm, y_); time.sleep(1.5); gclick(b["right"] - 1, y_); time.sleep(1.5)
        gdrag(b["right"], y_, SW + 300, y_, steps=60)
        cur = win32gui.GetCursorPos()
        stored = ds.Cells(k + 2, 2).Value
        res.append(dict(k=k + 1, target=V[k], name=V_NAMES[k], stored=stored, err=stored - V[k], cursor=cur,
                        view_shift=shift, frame_right_px=frame_right, bar_end_before=b["right"], datasheets_hidden=nds))
        print(res[-1], flush=True)
        esc(); esc(); time.sleep(0.8)
    out["drags"] = res
    S = [ds.Cells(i, 2).Value for i in range(2, 9)]
    out["stored"] = S

    # 4. trendline, equation, bake, crossings
    ch.ChartType = 51
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    tl = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Add", 3, 6))
    put(tl, "DisplayEquation", True)
    lbl = wc.Dispatch(getm(tl, "DataLabel")); put(lbl, "NumberFormat", "0.000000000000000E+00")
    out["label"] = getm(lbl, "Text")
    put(tl, "DisplayEquation", False)
    sh.Left = ptx(760); sh.Top = pty(250)
    refresh(sh)
    size, parts, info = bake(lab, sh)
    cols = seven(info, horizontal=False)
    out["n_columns"] = len(cols)
    for i, p in enumerate(parts): p.Name = f"P{i}"
    lab.p.SaveCopyAs(lab.tmp)
    xml = zipfile.ZipFile(lab.tmp).read("ppt/slides/slide1.xml").decode()
    geo = {}
    for m in re.finditer(r"<p:sp>.*?</p:sp>", xml, re.S):
        nm = re.search(r'name="([^"]+)"', m.group(0)).group(1)
        if nm.startswith("P") and "<a:custGeom>" in m.group(0):
            subs = _parse_geom(m.group(0))
            if subs: geo[nm] = np.vstack([nodes(sb) for sb in subs])
    tn = max(geo, key=lambda k: len(geo[k])); T = geo[tn]
    cols.sort(key=lambda d: d["L"])
    xc = np.array([d["L"] + d["W"] / 2 for d in cols]); top = np.array([d["T"] for d in cols])
    ax_, bx_ = np.polyfit(X, xc, 1); ay_, by_ = np.polyfit(S, top, 1)
    out["col_map"] = dict(x_per_unit=ax_, y_per_unit=ay_, resid=[float(np.abs(ax_ * np.array(X) + bx_ - xc).max()),
                                                               float(np.abs(ay_ * np.array(S) + by_ - top).max())])
    c = 4.0; yc = ay_ * c + by_
    xs = [x0 + (yc - y0) * (x1 - x0) / (y1 - y0) for (x0, y0), (x1, y1) in zip(T[:-1], T[1:])
          if (y0 - yc) * (y1 - yc) <= 0 and y0 != y1]
    out["trend_nodes"] = len(T)
    out["baked_crossings"] = sorted((x - bx_) / ax_ for x in xs)
finally:
    json.dump(out, open("f5_endtoend.json", "w"), indent=1, default=str)
    try: esc()
    except Exception: pass
    try: win32gui.ShowWindow(HWND, win32con.SW_MAXIMIZE)
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)

# exact comparison (Python floats / Fractions; targets are 15-digit floats of the exact P-numbers)
if "stored" in out:
    S = out["stored"]
    cS = lagrange(X, S); cV = lagrange(X, [Fr(v) for v in V])
    nums = [float(v.replace(" ", "")) for v in re.findall(r"[-+]?\s*\d\.\d+E[-+]\d+", out.get("label", "").replace("- ", "-").replace("+ ", "+"))]
    def roots(cf):
        return sorted(r.real for r in np.roots(np.array([float(x) for x in cf]) - np.r_[np.zeros(6), 4.0])
                      if abs(r.imag) < 1e-9 and 1 <= r.real <= 7)
    out["coeffs_exact_targets"] = [float(x) for x in cV]
    out["coeffs_stored_interp"] = [float(x) for x in cS]
    out["coeffs_label"] = nums
    out["label_vs_stored_relerr"] = [abs(a - float(b)) / max(abs(float(b)), 1e-300) for a, b in zip(nums, cS)]
    out["roots_y4_exact_targets"] = roots(cV); out["roots_y4_stored"] = roots(cS)
    out["value_err"] = [s - v for s, v in zip(S, V)]
    json.dump(out, open("f5_endtoend.json", "w"), indent=1, default=str)
    for k in ("stored", "value_err", "coeffs_exact_targets", "coeffs_stored_interp", "coeffs_label", "label_vs_stored_relerr",
              "roots_y4_exact_targets", "roots_y4_stored", "baked_crossings", "col_map"):
        print(k, out.get(k))
