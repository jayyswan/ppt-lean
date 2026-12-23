"""Probe S2 (subset): drag an adjust handle and an Edit Points node with the real mouse; compare the stored
value (COM read-back) with the value predicted from the pointer position. Snap-to-grid state is whatever the
user has; noted in output. Own presentation; takes screen and mouse."""
import time, ctypes, json
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from pywinauto import Desktop, mouse
from warplab import Lab
lab = Lab(visible=True); u = ctypes.windll.user32; out = {}
def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)
def drag(x0, y0, x1, y1, steps=30, dt=0.02):
    u.SetCursorPos(int(x0), int(y0)); time.sleep(0.4); u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.4)
    for k in range(1, steps + 1):
        u.SetCursorPos(int(round(x0 + (x1 - x0) * k / steps)), int(round(y0 + (y1 - y0) * k / steps))); time.sleep(dt)
    time.sleep(0.4); u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.8)
try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3
    uiwin().set_focus(); time.sleep(1); win.View.Zoom = 100; time.sleep(0.6)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    out["snap_to_grid"] = lab.app.CommandBars.GetPressedMso("SnapToGrid")
    # 1. roundRect adjust handle: x = left + adj * min(w,h)
    sh = lab.s.Shapes.AddShape(5, 200, 150, 300, 200); sh.Select(); time.sleep(0.5)
    a0 = sh.Adjustments.Item(1); hx = sh.Left + a0 * min(sh.Width, sh.Height); hy = sh.Top
    res = []
    for tgt in (0.30, 0.45, 0.123):
        cur = sh.Adjustments.Item(1); x0 = px(sh.Left + cur * 200); y0 = py(sh.Top)
        x1 = px(sh.Left + tgt * 200)
        drag(x0, y0, x1, y0)
        pred = (x1 - px(sh.Left)) / (px(sh.Left + 200) - px(sh.Left))
        res.append(dict(target=tgt, read=round(sh.Adjustments.Item(1), 6), predicted_from_pixel=round(pred, 6)))
        print(res[-1])
    out["adjust_handle"] = res
    # 2. Edit Points: node drag on a freeform triangle
    for s in list(lab.s.Shapes): s.Delete()
    fb = lab.s.Shapes.BuildFreeform(0, 200, 400); fb.AddNodes(0, 0, 500, 400); fb.AddNodes(0, 0, 350, 150); fb.AddNodes(0, 0, 200, 400)
    ff = fb.ConvertToShape(); ff.Fill.Visible = -1; ff.Select(); time.sleep(0.8)
    mouse.right_click(coords=(px(350), py(330))); time.sleep(1.0)
    found = [c for d in Desktop(backend="uia").windows() for c in d.descendants(control_type="MenuItem") if c.window_text() == "Edit Points"]
    found[0].click_input(); time.sleep(1.0)
    res = []
    for dxp, dyp in ((13, -7), (-29, 31), (3, 3)):
        n = ff.Nodes.Item(3).Points; X, Y = float(n[0][0]), float(n[0][1])
        x0, y0 = px(X), py(Y)
        drag(x0, y0, x0 + dxp, y0 + dyp)
        n2 = ff.Nodes.Item(3).Points; X2, Y2 = float(n2[0][0]), float(n2[0][1])
        pxpt = (px(X + 1) - px(X))
        res.append(dict(px_move=(dxp, dyp), pt_move_read=(round(X2 - X, 4), round(Y2 - Y, 4)), pt_move_expected=(round(dxp / pxpt, 4), round(dyp / pxpt, 4))))
        print(res[-1])
    out["edit_points_node"] = res
finally:
    json.dump(out, open("s2_drags.json", "w"), indent=1, default=str)
    lab.close()
