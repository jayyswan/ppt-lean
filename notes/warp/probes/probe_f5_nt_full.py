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

Stand-ins (equivalent menu picks / constructions done by COM): Insert Object, chart type, legend off, tick
labels none, Auto (un)ticked, Add Trendline, Copy / Paste Special / Ungroup, and placing each helper
rectangle at its constructed position. Real mouse: edge rectangle, datasheet copy/paste (7 points),
every chart move (snapped), every in-place resize, every bar drag. Data reads by COM are for checking only.

Usage: py probe_f5_nt_full.py -> f5_nt_full.json
"""
import ctypes, json, math, random, re, sys, time, zipfile
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import numpy as np
import win32gui
from warplab import _parse_geom, nodes
import _f5_nt as N, _f5_lock as H

SW = H.SW
N.FAST = "--fast" in sys.argv
OUTN = "f5_nt_full_fast.json" if N.FAST else "f5_nt_full.json"
r2, r3, c2 = math.sqrt(2), math.sqrt(3), 2 ** (1 / 3)
T = [2 + r2 / 2, math.pi, 2 + r3, 4 + c2 / 4, 3 * r3, 4 + r2, math.sqrt(30)]
ALPHA, BETA = 1 / 14, 1 / 160                       # u in [0.20, 0.40]
CAL_D = [(5, 650.0), (6, 500.0), (7, 380.0)]          # (category, constructed distance D in pt)
# Legend on with font autoscale off: for chart widths >= 345 pt the legend is a fixed 92 pt, the plot is the
# chart width minus a constant, and the clamp sits ~103 pt past the plot (f5_nt_fixedplot_legend.json).
out = dict(targets=T, alpha=ALPHA, beta=BETA, cal=[], clamps=[])
random.seed(7)


def save(): json.dump(out, open(OUTN, "w"), indent=1, default=str)


lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
try:
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    px, py = N.pxf(win)
    kx = (px(500) - px(100)) / 400.0
    ptx = lambda X: 100 + (X - px(100)) / kx
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")

    # 1. edge rectangle, drawn first
    rect = lab.s.Shapes.AddShape(1, ptx(SW - 40), 20, 12, 30); rect.Fill.ForeColor.RGB = 0x00C000   # narrow: its left side stays clear of chart edges
    H.focus(); rect.Select(); time.sleep(0.8)
    hx, hy = px(rect.Left + rect.Width), py(rect.Top + rect.Height / 2)
    H.gdrag(hx, hy, SW + 300, hy, steps=60)
    R = rect.Left + rect.Width
    out["edge"] = dict(R=R, px=px(R)); save()
    if abs(px(R) - (SW - 1)) > 1: raise RuntimeError(f"edge rectangle at {px(R)}")
    H.esc()

    # 2. chart with sample data; East extended to 7 points by datasheet copy/paste (mouse)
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

    def clamp(cat, D, tag):
        L = R - D
        helper = lab.s.Shapes.AddShape(1, L, sh.Top + sh.Height + 30, 40, 25); helper.Fill.ForeColor.RGB = 0xC08000
        N.activate(sh); N.inplace_resize(px(sh.Left) + 330); H.esc(); H.esc()
        if not N.FAST: H.refresh(sh)
        snapped, tries = False, []
        for attempt in range(4):
            H.focus(); gx, gy = px(sh.Left + 40), py(sh.Top + 40)
            H.gclick(gx, gy); N.W(1.0, 0.4)
            miss = random.choice([-3, -2, 2, 3]); jx, jy = random.randint(-15, 15), random.randint(-15, 15)
            dx = px(L) - px(sh.Left) + miss
            N.drag(gx + jx, gy + jy, gx + jx + dx, gy + jy, steps=60, dwell=0.5); N.W(1.0, 0.4)
            tries.append(dict(miss=miss, left=sh.Left)); H.esc()
            if abs(sh.Left - L) < 1e-3: snapped = True; break
        if not snapped: raise RuntimeError(f"{tag}: chart did not snap to helper at {L}: {tries}")
        N.activate(sh)
        r1 = N.inplace_resize(SW + 300)
        b = N.bar_drag(7 - cat, SW + 300)
        rec = dict(tag=tag, cat=cat, D=D, L=L, snap_tries=tries, graph=r1["GRAPH:"], frame_w=sh.Width,
                   CA=N.g(N.g(ch, "ChartArea"), "Width"), IW=N.g(N.g(ch, "PlotArea"), "InsideWidth"),
                   stored=ds.Cells(2, cat + 1).Value)
        H.esc(); H.esc(); helper.Delete()
        out["clamps"].append(rec); save(); print(rec, flush=True)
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

    # 3. calibration: three clamps, read back as ratios of baked lengths
    for cat, D in CAL_D: clamp(cat, D, f"cal{cat}")
    bc, parts, _ = bake_bars("cal_frozen"); drop(parts)
    clen = [bc["east"][cat - 1] for cat, _ in CAL_D]
    IWc = float(np.median(clen)) if max(clen) - min(clen) < 0.5 else bc["IW_grid"]   # clipped bars, else gridline
    auto(); time.sleep(0.5)
    bb, parts, _ = bake_bars("cal_auto"); drop(parts)
    cal = []
    for cat, D in CAL_D:
        q_ref = (bb["east"][cat - 1] / bb["ref"]) * (bc["ref"] / IWc)        # via the reference bar
        q = bc["east"][cat - 1] / bc["IW_grid"]                              # baked bars are not clipped
        cal.append(dict(cat=cat, D=D, ratio=q, r=q - 1, ratio_via_ref=q_ref, len=bc["east"][cat - 1]))
    hi_c = out["axis_c"][1]
    for c_r in cal:
        st = [r for r in out["clamps"] if r["tag"] == f"cal{c_r['cat']}"][0]["stored"]
        c_r["r_stored_check"] = st / hi_c - 1                                   # COM read, check only
    out["cal"] = cal; out["IW_c_bake"] = IWc
    rs = np.array([c_["r"] for c_ in cal]); Ds = np.array([c_["D"] for c_ in cal])
    # r (D - c) = m  ->  r*D = m + r*c : linear least squares in (m, c)
    A = np.c_[np.ones(3), rs]; m_, c_ = np.linalg.lstsq(A, rs * Ds, rcond=None)[0]
    out["fit"] = dict(c=c_, m=m_, resid=list(rs * Ds - (m_ + rs * c_))); save()
    print("calibration", out["cal"], out["fit"], flush=True)

    # 4. targets, axis frozen at its new automatic bounds
    out["axis_t"] = freeze(); N.refresh(sh)
    U = [ALPHA * t + BETA for t in T]
    Dk = [c_ + m_ / u for u in U]
    out["U"], out["Dk"] = U, Dk; save()
    if min(Dk) < 360 or max(Dk) > 700: raise RuntimeError(f"distances out of range: {Dk}")
    for k in range(7): clamp(k + 1, Dk[k], f"t{k + 1}")
    bt, parts, _ = bake_bars("t_frozen"); drop(parts)
    IWt = bt["IW_grid"]
    out["IW_t_bake"] = IWt
    hi_t = out["axis_t"][1]
    S = [ds.Cells(2, c).Value for c in range(2, 9)]
    out["stored"] = S
    out["stored_ratio_minus1_vs_u"] = [(s / hi_t - 1, u) for s, u in zip(S, U)]
    save()

    # 5. trendline, bake, read off
    auto(); ch.ChartType = 51
    s1 = N.g(ch, "SeriesCollection", 1)
    tl = N.g(N.g(s1, "Trendlines"), "Add", 3, 6)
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
finally:
    save()
    try: H.esc()
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
