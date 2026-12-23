"""Batch 2, F5: is the clamped edge rectangle reproducible? (rig as probe_f5_methods.py, no Graph)

Repeats the rectangle-handle drag into the right screen edge with variations: press exactly on the
handle vs 2 px inside, fast vs slow final approach, with and without other shapes nearby (smart guides),
and with the rectangle drawn as a new shape by a clamped drag (Insert > Rectangle tool). Records where
the right side lands, in screen px, against the clamped cursor.

Usage: py probe_f5_edgerect.py -> f5_edgerect.json
"""
import ctypes, json, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import win32gui, win32con
from pywinauto import Desktop
from warplab import Lab
import _f5_lock as H

SW, SH = H.SW, H.SH
u = ctypes.windll.user32
out = dict(runs=[])
lab = Lab(visible=True)
try:
    win = lab.p.Windows(1); win.Activate()
    t = lab.p.Name.split(".")[0]
    H.HWND = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
    win32gui.ShowWindow(H.HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(H.HWND, 420, 0, 2500, SH, True); time.sleep(1.0)
    H.focus(); win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.8)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    kx = (px(500) - px(100)) / 400.0; ky = (py(500) - py(100)) / 400.0
    ptx = lambda X_: 100 + (X_ - px(100)) / kx; pty = lambda Y_: 100 + (Y_ - py(100)) / ky

    def trial(label, inset=0, steps=60, dt=0.03, x_start=1600, y=200):
        r = lab.s.Shapes.AddShape(1, ptx(x_start), pty(y), 60, 40)
        H.focus(); r.Select(); time.sleep(0.6)
        hx, hy = px(r.Left + r.Width), py(r.Top + r.Height / 2)
        H.gdrag(hx - inset, hy, SW + 300, hy, steps=steps, dt=dt)
        cur = win32gui.GetCursorPos(); R = r.Left + r.Width
        out["runs"].append(dict(label=label, inset=inset, steps=steps, dt=dt, press=hx - inset, R_pt=R, R_px=px(R),
                                R_px_exact=(R - 100) * kx + px(100), cursor=cur))
        print(out["runs"][-1], flush=True)
        H.esc(); r.Delete(); time.sleep(0.4)

    for i in range(3): trial("plain")
    trial("inset2", inset=2)
    trial("slow", steps=150, dt=0.03)
    trial("from far left", x_start=1000)
    sh = lab.s.Shapes.AddShape(9, ptx(760), pty(330), 500, 260)        # a big shape nearby (smart guides)
    mk = lab.s.Shapes.AddShape(1, ptx(1100), pty(150), 20, 40)
    for i in range(3): trial("with shapes")
    # draw a new rectangle with the tool, corner dragged into the edge
    H.focus(); cb.ExecuteMso("ShapeRectangle"); time.sleep(0.8)
    x0, y0 = 1500, py(pty(700))
    H.gdrag(x0, y0, SW + 300, y0 + 60, steps=60)
    time.sleep(0.5)
    r = lab.s.Shapes(lab.s.Shapes.Count)
    out["drawn"] = dict(L_px=px(r.Left), R_pt=r.Left + r.Width, R_px_exact=(r.Left + r.Width - 100) * kx + px(100),
                        cursor=win32gui.GetCursorPos())
    print("drawn", out["drawn"], flush=True)
finally:
    json.dump(out, open("f5_edgerect.json", "w"), indent=1, default=str)
    try: H.esc()
    except Exception: pass
    try: win32gui.ShowWindow(H.HWND, win32con.SW_MAXIMIZE)
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
