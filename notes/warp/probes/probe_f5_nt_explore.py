"""F5 no-typing, step 0: what does a default Microsoft Graph chart look like, and does its in-place scale
follow the frame size? (no clicks; the frame size is set by COM as a stand-in for snapping)

Inserts MSGraph.Chart.8 with its sample data untouched, picks chart type Bar (a menu pick), and for several
frame widths activates it in place and screenshots it. Reports the auto axis, the plot area in Graph's
units, and the series fill colours, so later steps can find bars on screen.

Usage: py probe_f5_nt_explore.py -> f5_nt_explore.json, screenshots %TEMP%\\svgfill\\f5_ntx_*.png
"""
import ctypes, json, sys, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import numpy as np
import win32gui, win32con
from pywinauto import Desktop
from warplab import Lab
import _f5_lock as H
from _f5_common import getm as _g
import win32com.client as wc

def getm(o, name, *a):
    if not hasattr(o, "_oleobj_"): o = wc.Dispatch(o)
    return _g(o, name, *a)

WIDTHS = [float(w) for w in sys.argv[1:]] or [360.0, 480.0, 600.0]
out = dict(widths=WIDTHS, runs=[])
lab = Lab(visible=True)
try:
    win = lab.p.Windows(1); win.Activate()
    t = lab.p.Name.split(".")[0]
    H.HWND = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
    win32gui.ShowWindow(H.HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(H.HWND, 420, 0, H.SW - 420, H.SH - 40, True); time.sleep(1.0)
    H.focus(); win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.8)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    out["px_per_pt"] = (px(500) - px(100)) / 400
    sh = lab.s.Shapes.AddOLEObject(Left=40, Top=30, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
    out["default"] = dict(chart_type=ch.ChartType, plot_by=app.PlotBy, frame=(sh.Width, sh.Height),
                          sheet=[[ds.Cells(r, c).Value for c in range(1, 6)] for r in range(1, 5)])
    ch.ChartType = 57
    for w in WIDTHS:
        sh.LockAspectRatio = 0; sh.Width = w
        H.refresh(sh); time.sleep(0.5)
        r = dict(req=w, frame=(sh.Left, sh.Top, sh.Width, sh.Height))
        ax = getm(ch, "Axes", 2)
        r["axis"] = (getm(ax, "MinimumScale"), getm(ax, "MaximumScale"), getm(ax, "MajorUnit"))
        pa = getm(ch, "PlotArea"); ca = getm(ch, "ChartArea")
        r["plot"] = [getm(pa, k) for k in ("Left", "Top", "Width", "Height")]
        for k in ("InsideLeft", "InsideTop", "InsideWidth", "InsideHeight"):
            try: r.setdefault("inside", []).append(getm(pa, k))
            except Exception: pass
        try: r["chartarea"] = [getm(ca, k) for k in ("Left", "Top", "Width", "Height")]
        except Exception as e: r["chartarea"] = str(e)
        cols = []
        for i in range(1, 4):
            s = getm(ch, "SeriesCollection", i)
            cols.append(getm(getm(s, "Interior"), "Color"))
        r["series_bgr"] = cols
        r["frame_px"] = (px(sh.Left), py(sh.Top), px(sh.Left + sh.Width), py(sh.Top + sh.Height))
        H.grab(f"ntx_slide_{int(w)}")
        H.focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); H.hide_datasheets(); time.sleep(0.8)
        H.grab(f"ntx_inplace_{int(w)}")
        r["inplace_plot"] = [getm(getm(ch, "PlotArea"), k) for k in ("Left", "Top", "Width", "Height")]
        H.esc(); H.esc()
        out["runs"].append(r); print(r, flush=True)
finally:
    json.dump(out, open("f5_nt_explore.json", "w"), indent=1, default=str)
    try: win32gui.ShowWindow(H.HWND, win32con.SW_MAXIMIZE)
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
print(json.dumps(out["default"], default=str))
