"""F5 no-typing: Graph clamps a dragged bar at its own frame. Characterize the clamped value against the
chart-area width. Takes the mouse (only inside the PowerPoint window it opens).

Setup (each step is a menu pick or checkbox a user can make; done by COM here): default MSGraph chart with
its sample data, chart type Bar, no legend, no tick labels, value axis frozen at its automatic bounds
(Auto unticked). Then, for each release position, Graph's in-place right border is dragged there (absolute:
the border lands at the cursor), the East 3rd-Qtr bar is reset to its sample value 90 (by COM, test only)
and dragged far past the frame. Graph stores the value at its clamp, whatever the press offset.

Usage: py probe_f5_nt_clamp.py [release_x ...] -> f5_nt_clamp.json
"""
import ctypes, json, sys, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import numpy as np
import win32gui, win32con
import _f5_nt as N, _f5_lock as H

REL = [int(x) for x in sys.argv[1:]] or [900, 1050, 1200, 1350, 1500, 1650, 1800]
out = dict(release=REL, runs=[])
lab, win, hw = N.new()
try:
    win32gui.ShowWindow(hw, win32con.SW_MAXIMIZE); time.sleep(1)
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    px, py = N.pxf(win)
    sh = lab.s.Shapes.AddOLEObject(Left=100, Top=60, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; ds = ch.Application.DataSheet
    ch.ChartType = 57
    N.put(ch, "HasLegend", False)
    for a_ in (1, 2): N.put(N.g(ch, "Axes", a_), "TickLabelPosition", -4142)
    ax = N.g(ch, "Axes", 2)
    lo, hi = N.g(ax, "MinimumScale"), N.g(ax, "MaximumScale")
    N.put(ax, "MinimumScale", lo); N.put(ax, "MaximumScale", hi)      # = untick Auto (keeps the shown bounds)
    out["axis"] = (lo, hi)
    H.refresh(sh)
    for xr in REL:
        N.activate(sh)
        N.inplace_resize(xr)
        H.esc(); H.esc()
        ds.Cells(2, 4).Value = 90.0
        N.activate(sh)
        r = N.rects()
        a = H.grab("ntc"); bs = sorted(H.screen_bars(a), key=lambda b: b["yc"]); b0 = bs[1]
        s = (b0["right"] - b0["left"]) / 90.0
        N.bar_drag(1, H.SW + 200)
        V = ds.Cells(2, 4).Value
        pa = N.g(ch, "PlotArea"); ca = N.g(ch, "ChartArea")
        d = dict(release=xr, graph=r["GRAPH:"], frame_w=sh.Width,
                 CA=[N.g(ca, k) for k in ("Left", "Width")],
                 PA=[N.g(pa, k) for k in ("Left", "Width", "InsideLeft", "InsideWidth")],
                 bar0=(b0["left"], b0["right"]), px_per_unit=s, V=V,
                 clamp_px=b0["left"] + V * s, clamp_minus_right=b0["left"] + V * s - r["GRAPH:"][2])
        out["runs"].append(d); print(d, flush=True)
        H.esc(); H.esc()
finally:
    json.dump(out, open("f5_nt_clamp.json", "w"), indent=1, default=str)
    try: lab.close()
    except Exception as e: print("close", e)
R = out["runs"]
if len(R) >= 3:
    CA = np.array([d["CA"][1] for d in R]); V = np.array([d["V"] for d in R])
    IW = np.array([d["PA"][3] for d in R]); IL = np.array([d["PA"][2] for d in R])
    print("inside width vs CA:", np.polyfit(CA, IW, 1), "resid", IW - np.polyval(np.polyfit(CA, IW, 1), CA))
    print("inside left:", IL)
    # model: V = lo + (hi-lo) * (CA + e - IL) / IW  -> solve e per run
    lo, hi = out["axis"]
    e = (V - lo) / (hi - lo) * IW + IL - CA
    print("clamp offset e (pt beyond CA width):", e)
