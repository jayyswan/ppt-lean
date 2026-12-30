"""Probe S2/screenlock exactness: drag a rectangle's bottom-right handle by N pixels at several zoom
levels; read the stored width/height (EMU) back. Shows the drag lattice (grid snap, pixel size).
COM only observes; the drag is a real mouse drag. Own presentation; takes the screen and mouse."""
import time, ctypes, json, sys
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from pywinauto import Desktop
from warplab import Lab
lab = Lab(visible=True)
u = ctypes.windll.user32
def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)
def drag(x0, y0, x1, y1, steps=25, dt=0.02):
    u.SetCursorPos(int(x0), int(y0)); time.sleep(0.3); u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.3)
    for k in range(1, steps + 1):
        u.SetCursorPos(int(round(x0 + (x1 - x0) * k / steps)), int(round(y0 + (y1 - y0) * k / steps))); time.sleep(dt)
    time.sleep(0.3); u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.6)
out = []
cb = lab.app.CommandBars
snap0 = cb.GetPressedMso('SnapToGrid')
try:
    if snap0: cb.ExecuteMso('SnapToGrid')      # restore in finally
    print('snap to grid was', snap0, 'now', cb.GetPressedMso('SnapToGrid'))
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3
    uiwin().set_focus(); time.sleep(1)
    for zoom in (100, 400, 50):
        win.View.Zoom = zoom; time.sleep(0.8)
        for dx in (1, 2, 3, 5, 7, 11):
            for r in list(lab.s.Shapes): r.Delete()
            sh = lab.s.Shapes.AddShape(1, 200, 150, 120, 80); sh.Select(); time.sleep(0.5)
            x0 = win.PointsToScreenPixelsX(sh.Left + sh.Width); y0 = win.PointsToScreenPixelsY(sh.Top + sh.Height)
            w0, h0 = sh.Width, sh.Height
            drag(x0, y0, x0 + dx, y0 + dx)
            out.append(dict(zoom=zoom, dx_px=dx, w0=w0, w=sh.Width, dw_pt=sh.Width - w0, dh_pt=sh.Height - h0,
                            emu=round(sh.Width * 12700), left=sh.Left, top=sh.Top))
            print(out[-1])
    win.View.Zoom = 100
finally:
    if snap0 and not cb.GetPressedMso('SnapToGrid'): cb.ExecuteMso('SnapToGrid')
    print('snap restored', cb.GetPressedMso('SnapToGrid'))
    json.dump(out, open("drag_lattice.json", "w"), indent=1)
    lab.close()
