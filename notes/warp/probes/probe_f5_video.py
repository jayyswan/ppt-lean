"""Batch 2, F5: annotated video of the screen-snap recipe, end to end (sextic with P coefficients).

The recipe of PROBE-RESULTS-batch2.md (F5 consistency section): edge rectangle first, fixed-layout Graph
bar chart, one calibration bake, a narrow rational axis window per target, clamped drags, then trendline,
bake and read-off. Recorded with _f5_video.Recorder (needs imageio-ffmpeg on sys.path: pass its folder).
Mouse actions are real; settings that a user would make in dialogs are made by COM and described in the
captions; the snap of the chart to the edge rectangle is done by script placement.

Usage: py probe_f5_video.py <imageio-ffmpeg dir> <out.mp4> -> f5_video.json
"""
import ctypes, json, math, os, re, sys, time, zipfile
ctypes.windll.shcore.SetProcessDpiAwareness(2)
sys.path.insert(0, sys.argv[1]); OUT_MP4 = sys.argv[2]
import numpy as np
import win32gui, win32con
import win32com.client as wc
from pywinauto import Desktop
from warplab import Lab, _parse_geom, nodes
import _f5_lock as H
from _f5_common import getm
from _f5_video import Recorder

SW, SH = H.SW, H.SH
r2, r3, c2 = math.sqrt(2), math.sqrt(3), 2 ** (1 / 3)
V = [2 + r2 / 2, math.pi, 2 + r3, 4 + c2 / 4, 3 * r3, 4 + r2, math.sqrt(30)]
VN = ["2 + √2/2", "π", "2 + √3", "4 + ∛2/4", "3√3", "4 + √2", "√30"]
X = list(range(1, 8)); WZ = 0.3
out = dict(targets=dict(zip(VN, V)))


def set_window(ch, lo, hi):
    ax = getm(ch, "Axes", 2)
    H.put(ax, "MaximumScale", float(hi)); H.put(ax, "MinimumScale", float(lo)); H.put(ax, "MaximumScale", float(hi))


def window_for(v, w):
    step = w / 10; lo = math.floor((v - 0.7 * w) / step) * step
    return round(lo, 10), round(lo + w, 10)


def fmt(x): return f"{x:.6g}"


rec = Recorder(OUT_MP4, (420, 0, SW, SH - 40))
rec.masks = [(1700, 0, 1800, 50)]        # PowerPoint account avatar (title bar)
rec.start()
lab = None
try:
    rec.card("Screen-snap in PowerPoint + Microsoft Graph",
             "Goal: draw y = p(x) for a sextic p whose coefficients are irrational (in P), using only drawing and "
             "dragging, by pinning drags to the edge of the screen.\n"
             "The 7 values p(1), ..., p(7) are 2+√2/2, π, 2+√3, 4+∛2/4, 3√3, 4+√2, √30. They fix p uniquely.\n"
             "Idealized (ruled): pixels are exact; a dragged value is exact even though Graph rounds what it stores.\n"
             "Mouse actions in this video are real. Settings you would make in dialogs are applied by script and "
             "explained in the captions. Windows display scaling: 100%.", 9)
    rec.say("1 · Set up", "Open a blank deck at 100% zoom. Turn off Snap to Grid and Snap to Shapes. Push the PowerPoint "
            "window to the right until the editing area crosses the right edge of the screen.")
    lab = Lab(visible=True)
    win = lab.p.Windows(1); win.Activate()
    t = lab.p.Name.split(".")[0]
    H.HWND = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
    win32gui.ShowWindow(H.HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(H.HWND, 420, 0, 2500, SH, True); time.sleep(1.0)
    out["window"] = win32gui.GetWindowRect(H.HWND)
    H.focus(); win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.8)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    kx = (px(500) - px(100)) / 400.0; ky = (py(500) - py(100)) / 400.0
    ptx = lambda X_: 100 + (X_ - px(100)) / kx; pty = lambda Y_: 100 + (Y_ - py(100)) / ky
    if abs(kx - 4 / 3) > 0.01: raise RuntimeError(f"display not at 100 % (px/pt {kx})")
    time.sleep(3)

    # 2. edge rectangle
    rec.say("2 · Mark the screen edge (do this first)",
            "Draw a rectangle before any other shape (smart guides would snap it to other shapes). Select it and drag "
            "its right handle past the screen: the cursor stops on the last pixel column, so the side lands exactly on the edge.")
    rect = lab.s.Shapes.AddShape(1, ptx(1600), pty(200), 60, 40); rect.Fill.ForeColor.RGB = 0x00C000
    time.sleep(2.5)
    H.focus(); rect.Select(); time.sleep(0.8)
    hx, hy = px(rect.Left + rect.Width), py(rect.Top + rect.Height / 2)
    H.gdrag(hx, hy, SW + 300, hy, steps=70)
    R = rect.Left + rect.Width
    if px(R) != SW - 1: raise RuntimeError(f"edge rectangle landed at {px(R)} px")
    out["edge"] = dict(R_pt=R, R_px=px(R))
    rec.say(note=f"side at {R:.2f} pt = pixel {px(R)} (last column)")
    time.sleep(3); H.esc()

    # 3. chart
    rec.say("3 · Insert a Microsoft Graph chart",
            "Insert > Object > Microsoft Graph Chart. Chart type: Bar (horizontal bars). Fixed layout: no tick labels, "
            "plot area at a fixed position, no legend, value axis 0 to 6. (Applied by script.)")
    sh = lab.s.Shapes.AddOLEObject(Left=ptx(760), Top=pty(330), ClassName="MSGraph.Chart.8")
    sh.Width, sh.Height = 500.0, 260.0
    ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
    ds.Cells.ClearContents(); ds.Cells(1, 2).Value = "y"
    Y0 = [1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0]
    for i, y in enumerate(Y0): ds.Cells(i + 2, 1).Value = i + 1; ds.Cells(i + 2, 2).Value = y
    app.PlotBy = 2; ch.ChartType = 57
    H.put(ch, "HasLegend", False); set_window(ch, 0, 6)
    for a_ in (1, 2): H.put(getm(ch, "Axes", a_), "TickLabelPosition", -4142)
    pa = getm(ch, "PlotArea")
    for k_, v_ in (("Left", 20.0), ("Top", 20.0), ("Width", 460.0), ("Height", 220.0)): H.put(pa, k_, v_)
    H.refresh(sh); time.sleep(3)

    # 4. calibration bake
    rec.say("4 · Calibrate once",
            "Copy the chart, then Paste Special > Picture (Enhanced Metafile), then Ungroup twice. The baked bars are "
            "ordinary shapes: their ends show where each axis level sits on the slide. One bake serves every axis window.")
    time.sleep(2)
    size, parts, info = H.bake(lab, sh)
    bars = H.seven(info, horizontal=True); bars.sort(key=lambda d: d["W"])
    right = np.array([d["L"] + d["W"] - sh.Left for d in bars])
    b_, a_ = np.polyfit(Y0, right, 1)
    bar_yc = [d["T"] + d["H"] / 2 - sh.Top for d in bars]
    left_pt, width_pt = a_, 6 * b_
    xoff = lambda v, lo, hi: left_pt + (v - lo) / (hi - lo) * width_pt
    out["calib"] = dict(a=a_, b=b_)
    rec.say(note=f"level v at {a_:.2f} + {b_:.3f}·v pt from the chart's left edge")
    for p in parts:
        try: p.Left = p.Left + 0; p.Top = p.Top + 300
        except Exception: pass
    time.sleep(3.5)
    for p in parts: p.Delete()
    for i in range(7): ds.Cells(i + 2, 2).Value = 0.0

    # 5. targets
    res = []
    for k in range(7):
        rec.speed = 1 if k < 2 else 3
        lo, hi = window_for(V[k], WZ)
        rec.say(f"5.{k + 1} · Value {k + 1} of 7:  p({k + 1}) = {VN[k]} ≈ {V[k]:.6f}",
                f"Set the value axis to [{lo:g}, {hi:g}] (typed rational bounds; a narrow window means more pixels per "
                f"unit, and Graph stores finer values). Move the chart so level {VN[k]} sits on the green rectangle's side "
                f"(by hand: snap it to a helper rectangle; placed by script here). Bar {k + 1} starts inside the window.")
        set_window(ch, lo, hi); ds.Cells(k + 2, 2).Value = lo + 0.3 * (hi - lo)
        sh.Left = R - xoff(V[k], lo, hi); time.sleep(0.5)
        H.refresh(sh); time.sleep(2.5 if k < 2 else 1.0)
        rec.say(text="Double-click the chart to edit it in place. Click bar %d once (selects the series), click it again "
                     "(selects just this bar), then press on its end and drag right, past the screen edge." % (k + 1))
        H.focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); H.hide_datasheets(); time.sleep(0.5); H.focus()
        a1 = H.grab(f"v_in{k}")
        bs = H.screen_bars(a1)
        ye = py(sh.Top + bar_yc[k])
        b = min(bs, key=lambda b: abs(b["yc"] - ye)) if bs else None
        if b is None or abs(b["yc"] - ye) > 6: raise RuntimeError(f"bar {k}: none near {ye}: {bs}")
        y_ = int(round(b["yc"])); xm = (b["left"] + b["right"]) // 2
        H.gclick(xm, y_); time.sleep(1.5); H.gclick(xm, y_); time.sleep(1.5); H.gclick(b["right"] - 1, y_); time.sleep(1.5)
        H.gdrag(b["right"], y_, SW + 300, y_, steps=70)
        stored = ds.Cells(k + 2, 2).Value
        res.append(dict(k=k + 1, target=V[k], window=(lo, hi), stored=stored, err=stored - V[k]))
        rec.say(note=f"stored {fmt(stored)}   target {V[k]:.6f}   error {stored - V[k]:+.1e}")
        print(res[-1], flush=True)
        time.sleep(3.5 if k < 2 else 2.0)
        H.esc(); H.esc(); time.sleep(0.8)
    rec.speed = 1
    out["drags"] = res
    S = [ds.Cells(i, 2).Value for i in range(2, 9)]; out["stored"] = S

    # 6. trendline
    rec.say("6 · Trendline: the sextic itself",
            "Value axis back to 0 to 6, chart type Column. Chart > Add Trendline > Polynomial, order 6. Through 7 points "
            "this is exactly the interpolating sextic: the trendline is the graph of p.",
            note="stored: " + ", ".join(fmt(v) for v in S))
    set_window(ch, 0, 6); ch.ChartType = 51
    H.put(getm(ch, "Axes", 2), "TickLabelPosition", 4)
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    tl = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Add", 3, 6))
    H.put(tl, "DisplayEquation", True)
    lbl = wc.Dispatch(getm(tl, "DataLabel")); H.put(lbl, "NumberFormat", "0.000000000000000E+00")
    out["label"] = getm(lbl, "Text"); H.put(lbl, "NumberFormat", "0.0000")
    sh.Left = ptx(820); sh.Top = pty(300)
    H.refresh(sh); time.sleep(6)

    # 7. bake and read
    rec.say("7 · Bake the curve and read a number off it",
            "Paste Special > Picture (Enhanced Metafile) and Ungroup again: the trendline becomes an ordinary freeform "
            "curve on the slide. Intersect it with a line at height 4 to read off x with p(x) = 4.")
    H.put(tl, "DisplayEquation", False); H.refresh(sh)
    size, parts, info = H.bake(lab, sh)
    sh.Left = ptx(820) - 1000                                   # original chart moved off view; the bake stays
    cols = H.seven(info, horizontal=False)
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
    trend = [p for p in parts if p.Name == tn][0]
    trend.Line.ForeColor.RGB = 0xD07000; trend.Line.Weight = 3
    cols.sort(key=lambda d: d["L"])
    xc = np.array([d["L"] + d["W"] / 2 for d in cols]); top = np.array([d["T"] for d in cols])
    ax_, bx_ = np.polyfit(X, xc, 1); ay_, by_ = np.polyfit(S, top, 1)
    c = 4.0; yc = ay_ * c + by_
    xs = [x0 + (yc - y0) * (x1 - x0) / (y1 - y0) for (x0, y0), (x1, y1) in zip(T[:-1], T[1:])
          if (y0 - yc) * (y1 - yc) <= 0 and y0 != y1]
    xr = sorted((x - bx_) / ax_ for x in xs)
    line = lab.s.Shapes.AddLine(T[:, 0].min() - 20, yc, T[:, 0].max() + 20, yc)
    line.Line.ForeColor.RGB = 0x0000FF; line.Line.Weight = 2
    for x in xs:
        dot = lab.s.Shapes.AddShape(9, x - 6, yc - 6, 12, 12); dot.Fill.ForeColor.RGB = 0x0000FF; dot.Line.Visible = 0
    cV = H.lagrange(X, [H.Fr(v) for v in V])
    ex = sorted(r.real for r in np.roots(np.array([float(x) for x in cV]) - np.r_[np.zeros(6), c])
                if abs(r.imag) < 1e-9 and 1 <= r.real <= 7)
    out.update(baked_crossings=xr, exact_crossings=ex, trend_nodes=len(T))
    rec.say(note=f"curve meets y = 4 at x = {xr[0]:.4f}   exact sextic: {ex[0]:.4f}" if xr and ex else "no crossing")
    time.sleep(8)
    rec.card("Summary",
             f"Seven values set by screen-locked drags (stored to Graph's precision): {', '.join(fmt(v) for v in S)}.\n"
             f"Largest error vs the exact values: {max(abs(r['err']) for r in res):.1e}, about one pixel of each zoomed axis.\n"
             f"The order-6 trendline is the sextic through them; baked into a freeform, it meets y = 4 at x = "
             f"{xr[0]:.4f} (exact sextic: {ex[0]:.4f}).\n"
             "With pixels and stored values idealized, each step is exact: the drawn curve is the graph of a sextic "
             "with coefficients in P.\nNot shown by hand: snapping the chart to the edge rectangle (placed by script).", 10)
finally:
    rec.stop()
    json.dump(out, open("f5_video.json", "w"), indent=1, default=str)
    if lab:
        try: H.esc()
        except Exception: pass
        try: win32gui.ShowWindow(H.HWND, win32con.SW_MAXIMIZE)
        except Exception: pass
        try: lab.close()
        except Exception as e: print("close", e)
print("frames", rec.frames, "->", OUT_MP4)
