"""Batch 2, F5: ways to make screen-locked Graph drags easier and more consistent.

Same rig as probe_f5_endtoend.py (100 % scaling, PowerPoint across the right screen edge, edge rectangle,
fixed-layout Graph bar chart). Questions:
 Z  axis zoom: target pi with value-axis windows of width 6, 1, 0.3, 0.1, 0.03 (typed rational bounds).
    Does the error shrink, and does Graph's rounding of drag values get finer?
 C  one calibration: with a fixed plot area and no tick labels, is level -> slide x given by the axis
    bounds alone? Checked by a second bake at a zoomed window against the prediction from the first.
 R  repeatability: each configuration is dragged twice.
 O  press offset: one extra drag pressed 3 px inside the bar end.
Before each drag every bar is typed to a value inside the window (so all 7 are visible), and bar 4 is
the one dragged.

Usage: py probe_f5_methods.py [--edge-first] -> f5_methods.json / f5_methods_edgefirst.json
(The edge rectangle is now always drawn before any other shape: smart guides snapped it 5 px short in
the first run, f5_methods.json. --edge-first runs the short series.), screenshots %TEMP%\\svgfill\\f5_m_*.png
"""
import ctypes, json, math, os, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import numpy as np
import win32gui, win32con
from pywinauto import Desktop
from warplab import Lab
import _f5_lock as H
from _f5_common import getm

SW, SH = H.SW, H.SH
PI = math.pi
CH_W, CH_H = 500.0, 260.0
import sys
FIRST = "--edge-first" in sys.argv
OUTF = "f5_methods_edgefirst.json" if FIRST else "f5_methods.json"
out = dict(edge_first=FIRST)


def set_window(ch, lo, hi):
    ax = getm(ch, "Axes", 2)
    H.put(ax, "MaximumScale", float(hi)); H.put(ax, "MinimumScale", float(lo)); H.put(ax, "MaximumScale", float(hi))


def fill(ds, v):
    for i in range(7): ds.Cells(i + 2, 2).Value = v


def window_for(v, w):
    """Rational window of width w with v at about 70 %: lo is rounded to a multiple of w/10."""
    step = w / 10; lo = math.floor((v - 0.7 * w) / step) * step
    return round(lo, 10), round(lo + w, 10)


lab = Lab(visible=True)
try:
    win = lab.p.Windows(1); win.Activate()
    t = lab.p.Name.split(".")[0]
    H.HWND = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
    win32gui.ShowWindow(H.HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(H.HWND, 420, 0, 2500, SH, True); time.sleep(1.0)
    out["window"] = win32gui.GetWindowRect(H.HWND)
    H.focus()
    win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.8)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    kx = (px(500) - px(100)) / 400.0; ky = (py(500) - py(100)) / 400.0
    ptx = lambda X_: 100 + (X_ - px(100)) / kx; pty = lambda Y_: 100 + (Y_ - py(100)) / ky
    if abs(kx - 4 / 3) > 0.01: raise RuntimeError(f"display not at 100 % (px/pt {kx})")

    rect = lab.s.Shapes.AddShape(1, ptx(1600), pty(200), 60, 40); rect.Fill.ForeColor.RGB = 0x00C000
    H.focus(); rect.Select(); time.sleep(0.6)
    hx, hy = px(rect.Left + rect.Width), py(rect.Top + rect.Height / 2)
    H.gdrag(hx, hy, SW + 300, hy, steps=60)
    R = rect.Left + rect.Width
    if px(R) != SW - 1: raise RuntimeError(f"edge rectangle landed at {px(R)} px, not {SW - 1}")
    out["edge"] = dict(R_pt=R, R_px=px(R), cursor=win32gui.GetCursorPos())
    print("edge", out["edge"], flush=True)
    H.esc()

    sh = lab.s.Shapes.AddOLEObject(Left=ptx(760), Top=pty(330), ClassName="MSGraph.Chart.8")
    sh.Width, sh.Height = CH_W, CH_H
    ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
    ds.Cells.ClearContents(); ds.Cells(1, 2).Value = "y"
    Y0 = [1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0]
    for i, y in enumerate(Y0): ds.Cells(i + 2, 1).Value = i + 1; ds.Cells(i + 2, 2).Value = y
    app.PlotBy = 2; ch.ChartType = 57
    H.put(ch, "HasLegend", False)
    set_window(ch, 0, 6)
    for a_ in (1, 2): H.put(getm(ch, "Axes", a_), "TickLabelPosition", -4142)
    pa = getm(ch, "PlotArea")
    for k_, v_ in (("Left", 20.0), ("Top", 20.0), ("Width", 460.0), ("Height", 220.0)): H.put(pa, k_, v_)
    mk = lab.s.Shapes.AddShape(1, ptx(1100), pty(150), 20, 40); mk.Fill.ForeColor.RGB = 0x0000FF; mk.Line.Visible = 0

    # C: calibration at [0, 6], then a check bake at a zoomed window
    def calib(lo, hi, vals):
        for i, y in enumerate(vals): ds.Cells(i + 2, 2).Value = y
        set_window(ch, lo, hi); H.refresh(sh)
        size, parts, info = H.bake(lab, sh)
        bars = H.seven(info, horizontal=True)
        if len(bars) != 7: raise RuntimeError(f"bake [{lo},{hi}]: {len(bars)} bars")
        bars.sort(key=lambda d: d["W"])
        right = np.array([d["L"] + d["W"] - sh.Left for d in bars])
        for p in parts: p.Delete()
        return dict(size=size, vals=sorted(vals), right=right.tolist())
    c0 = calib(0, 6, Y0)
    b_, a_ = np.polyfit(c0["vals"], c0["right"], 1)        # right(v) = a + b v  at [0, 6]
    left_pt, width_pt = a_, 6 * b_                           # plot inner: level lo at left_pt, span width_pt
    xoff = lambda v, lo, hi: left_pt + (v - lo) / (hi - lo) * width_pt
    lo1, hi1 = 3.0, 3.3
    c1 = calib(lo1, hi1, [3.03, 3.07, 3.11, 3.15, 3.19, 3.23, 3.27])
    pred = [xoff(v, lo1, hi1) for v in c1["vals"]]
    out["calib"] = dict(a=a_, b=b_, resid0=float(np.abs(a_ + b_ * np.array(c0["vals"]) - c0["right"]).max()),
                        zoom_check=dict(window=(lo1, hi1), measured=c1["right"], predicted=pred,
                                        max_err_pt=float(np.abs(np.array(pred) - c1["right"]).max())))
    print("calib", out["calib"], flush=True)

    # Z, R, O: drags
    mx, my = px(mk.Left), py(mk.Top)
    runs = []
    plan = [(6, 0), (1, 0), (0.3, 0), (0.1, 0), (0.03, 0)] if FIRST else [(6, 0), (6, 0), (1, 0), (1, 0), (0.3, 0), (0.3, 0), (0.1, 0), (0.1, 0), (0.03, 0), (0.03, 0), (0.3, 3)]
    for j, (w, inset) in enumerate(plan):
        lo, hi = (0.0, 6.0) if w == 6 else window_for(PI, w)
        set_window(ch, lo, hi); fill(ds, lo + 0.3 * (hi - lo))
        sh.Left = R - xoff(PI, lo, hi); time.sleep(0.5)
        if px(sh.Left + sh.Width) > out["window"][2] - 40: raise RuntimeError("chart frame past the canvas")
        H.focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); H.hide_datasheets(); time.sleep(0.5); H.focus()
        a1 = H.grab(f"m_in{j}"); m1 = H.marker_px(a1, mx, my, r=220)
        bs = H.screen_bars(a1)
        if len(bs) != 7: raise RuntimeError(f"run {j}: {len(bs)} bars")
        b = sorted(bs, key=lambda b: b["yc"])[3]
        y_ = int(round(b["yc"])); xm = (b["left"] + b["right"]) // 2
        H.gclick(xm, y_); time.sleep(1.5); H.gclick(xm, y_); time.sleep(1.5); H.gclick(b["right"] - 1, y_); time.sleep(1.5)
        H.gdrag(b["right"] - inset, y_, SW + 300, y_, steps=60)
        stored = ds.Cells(5, 2).Value
        ppu = width_pt / (hi - lo) * kx
        runs.append(dict(run=j, width=w, window=(lo, hi), inset_px=inset, stored=stored, err=stored - PI,
                         err_px=(stored - PI) * ppu, px_per_unit=ppu, cursor=win32gui.GetCursorPos(),
                         marker_dx=(m1[0] - px(mk.Left)) if m1 else None, others=[ds.Cells(i, 2).Value for i in (2, 3, 4, 6, 7, 8)]))
        print({k: runs[-1][k] for k in ("run", "width", "window", "inset_px", "stored", "err", "err_px", "px_per_unit")}, flush=True)
        H.esc(); H.esc(); time.sleep(0.8)
    out["runs"] = runs
finally:
    json.dump(out, open(OUTF, "w"), indent=1, default=str)
    try: H.esc()
    except Exception: pass
    try: win32gui.ShowWindow(H.HWND, win32con.SW_MAXIMIZE)
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
