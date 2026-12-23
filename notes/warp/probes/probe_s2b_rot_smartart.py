"""Probe S2b: rotation-handle drag (angle vs atan2 of pointer) and SmartArt node drag then relayout (add a node).
Real mouse drags; COM read-back. Own presentation; takes screen and mouse."""
import time, ctypes, json, math
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from pywinauto import Desktop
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
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3; uiwin().set_focus(); time.sleep(1); win.View.Zoom = 100; time.sleep(0.6)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    out["snap_to_grid"] = lab.app.CommandBars.GetPressedMso("SnapToGrid")
    sh = lab.s.Shapes.AddShape(1, 300, 200, 200, 120); sh.Select(); time.sleep(0.6)
    cxp, cyp = px(400), py(260); topp = py(200)
    # locate the rotation handle: press above top-centre at increasing offsets until Rotation changes on a small drag
    handle = None
    for off in range(12, 60, 4):
        drag(cxp, topp - off, cxp + 30, topp - off, steps=10)
        if abs(sh.Rotation) > 1e-6: handle = off; break
        sh.Select(); time.sleep(0.3)
    out["rot_handle_offset_px"] = handle; print("handle offset", handle, "rotation", sh.Rotation)
    if handle:
        res = []
        for ang_deg in (20.0, 47.0, 113.0, -35.0):
            r = math.hypot(cxp - cxp, handle)          # pointer radius from centre
            R = 160
            tx = cxp + R * math.sin(math.radians(ang_deg)); ty = cyp - R * math.cos(math.radians(ang_deg))
            hx = cxp + (cyp - (topp - handle)) * math.sin(math.radians(sh.Rotation)); hy = cyp - (cyp - (topp - handle)) * math.cos(math.radians(sh.Rotation))
            drag(hx, hy, tx, ty)
            res.append(dict(pointer_angle_deg=ang_deg, read_rotation=round(sh.Rotation, 4)))
            print(res[-1])
        out["rotation_drag"] = res
    # SmartArt node drag then relayout
    for s in list(lab.s.Shapes): s.Delete()
    lay = [L for L in lab.app.SmartArtLayouts if L.Name == "Basic Cycle"][0]
    sa_sh = lab.s.Shapes.AddSmartArt(lay, 150, 80, 500, 380); sa = sa_sh.SmartArt
    while sa.AllNodes.Count < 5: sa.AllNodes.Add()
    def cent(): return [(round(sa.AllNodes(i).Shapes(1).Left + sa.AllNodes(i).Shapes(1).Width / 2, 2), round(sa.AllNodes(i).Shapes(1).Top + sa.AllNodes(i).Shapes(1).Height / 2, 2)) for i in range(1, sa.AllNodes.Count + 1)]
    before = cent(); sa_sh.Select(); time.sleep(0.6)
    n1 = sa.AllNodes(1).Shapes(1); x0, y0 = px(n1.Left + n1.Width / 2), py(n1.Top + n1.Height / 2)
    uiwin().set_focus()
    drag(x0, y0, x0 + 60, y0 + 40)
    moved = cent()
    sa.AllNodes.Add(); time.sleep(0.8); relaid = cent()
    out["smartart"] = dict(before=before, after_drag=moved, after_add_node=relaid)
    print("before", before); print("after drag", moved); print("after add", relaid)
finally:
    json.dump(out, open("s2b_rot_smartart.json", "w"), indent=1, default=str)
    lab.close()
