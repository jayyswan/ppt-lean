"""Batch 2, F2: does any drag snap onto the *outline* of a curve (nearest point / perpendicular foot)?

Own presentation. Snap to grid OFF, "Snap objects to other objects" ON (both toggled by ExecuteMso in
this presentation only; the state is read back from the saved viewProps.xml). Real mouse drags, about
60 steps, released a few pixels off a large ellipse outline (and a Bezier freeform outline), at angles
away from the ellipse's 8 connection sites and its bounding-box extremes. COM reads the final position.

Subjects: end of a straight line (handle drag), Edit Points node of an open freeform, end of a straight
connector, a small circle moved bodily (its centre).

Usage: py probe_f2_snap.py [OFF_PX [line,node,connector,circle]]  -> f2_snap[_...].json. Takes the screen and mouse.
"""
import time, ctypes, json, math, re, zipfile
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import numpy as np
from pywinauto import Desktop, mouse
from warplab import Lab

u = ctypes.windll.user32
import sys as _s
OUTF = 'f2_snap.json' if len(_s.argv) < 2 else f'f2_snap_{_s.argv[1]}px_{_s.argv[2] if len(_s.argv) > 2 else "all"}.json'
lab = Lab(visible=True)
out = {}


def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)


def drag(x0, y0, x1, y1, steps=60, dt=0.025):
    u.SetCursorPos(int(round(x0)), int(round(y0))); time.sleep(0.4)
    u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.4)
    for k in range(1, steps + 1):
        u.SetCursorPos(int(round(x0 + (x1 - x0) * k / steps)), int(round(y0 + (y1 - y0) * k / steps)))
        time.sleep(dt)
    time.sleep(0.5); u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.8)


# ---- target geometry
CX, CY, A, B = 480.0, 270.0, 260.0, 170.0          # ellipse centre and semi-axes (pt)


def ell_pt(t): return np.array([CX + A * math.cos(t), CY - B * math.sin(t)])   # y down


def ell_normal(t):
    n = np.array([B * math.cos(t), -A * math.sin(t)]); return n / np.linalg.norm(n)


TT = np.linspace(0, 2 * math.pi, 200001)
EX, EY = CX + A * np.cos(TT), CY - B * np.sin(TT)


def ell_foot(p):
    d = np.hypot(EX - p[0], EY - p[1]); i = int(d.argmin())
    return float(d[i]), np.array([EX[i], EY[i]])


BEZ = [(150, 470), (330, 300), (600, 560), (800, 380)]   # cubic Bezier freeform target (pt)
_s = np.linspace(0, 1, 200001)[:, None]
_P = [np.array(p, float) for p in BEZ]
BX = ((1 - _s) ** 3 * _P[0] + 3 * (1 - _s) ** 2 * _s * _P[1] + 3 * (1 - _s) * _s ** 2 * _P[2]
      + _s ** 3 * _P[3])


def bez_foot(p):
    d = np.hypot(BX[:, 0] - p[0], BX[:, 1] - p[1]); i = int(d.argmin())
    return float(d[i]), BX[i]


def bez_normal(s):
    s = float(s)
    d = (3 * (1 - s) ** 2 * (_P[1] - _P[0]) + 6 * (1 - s) * s * (_P[2] - _P[1])
         + 3 * s ** 2 * (_P[3] - _P[2]))
    n = np.array([-d[1], d[0]]); return n / np.linalg.norm(n)


def line_ends(sh):
    L, T, W, H = sh.Left, sh.Top, sh.Width, sh.Height
    b = (L + (W if sh.HorizontalFlip else 0), T + (H if sh.VerticalFlip else 0))
    e = (L + (0 if sh.HorizontalFlip else W), T + (0 if sh.VerticalFlip else H))
    return np.array(b), np.array(e)


def record(kind, target, pointer_pt, got):
    foot_d, foot = (ell_foot if target == "ellipse" else bez_foot)(got)
    pf_d, pfoot = (ell_foot if target == "ellipse" else bez_foot)(pointer_pt)
    r = dict(subject=kind, target=target, pointer_pt=[round(v, 3) for v in pointer_pt],
             pointer_dist_to_outline=round(pf_d, 3), final=[round(float(v), 4) for v in got],
             final_dist_to_outline=round(foot_d, 4),
             final_minus_pointer=[round(float(v), 3) for v in got - pointer_pt],
             perp_foot_of_pointer=[round(float(v), 3) for v in pfoot],
             final_minus_perp_foot=[round(float(v), 3) for v in got - pfoot])
    r["on_outline"] = foot_d < 0.05
    print(r)
    return r


try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3
    uiwin().set_focus(); time.sleep(1)
    win.ViewType = 9; time.sleep(0.3)
    win.View.ZoomToFit = True; time.sleep(0.8)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid"); time.sleep(0.4)
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes"); time.sleep(0.4)
    out["snap_to_grid"] = cb.GetPressedMso("SnapToGrid")
    out["snap_to_shapes"] = cb.GetPressedMso("SnapToShapes")
    lab.p.SaveCopyAs(lab.tmp)
    out["viewProps"] = re.findall(r"<p:cSldViewPr[^>]*>",
                                  zipfile.ZipFile(lab.tmp).read("ppt/viewProps.xml").decode())
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    k = (px(900) - px(100)) / 800.0
    out["px_per_pt"] = k
    print(out)
    pt_of = lambda X, Y: np.array([(X - px(0)) / k, (Y - py(0)) / k])
    import sys
    OFF_PX = float(sys.argv[1]) if len(sys.argv) > 1 else 4   # release this many px outside
    ONLY = sys.argv[2].split(",") if len(sys.argv) > 2 else None
    out["off_px"] = OFF_PX
    ANG = [25.0, 115.0, 205.0]
    res = []

    def ell_target(a_deg, off_px=OFF_PX):
        t = math.radians(a_deg); q = ell_pt(t) + ell_normal(t) * off_px / k
        return q, (px(q[0]), py(q[1]))

    def bez_target(s, off_px=OFF_PX):
        i = int(s * (len(BX) - 1)); q = BX[i] + bez_normal(s) * off_px / k
        return q, (px(q[0]), py(q[1]))

    def new_target(kind):
        for s in list(lab.s.Shapes): s.Delete()
        if kind == "ellipse":
            e = lab.s.Shapes.AddShape(9, CX - A, CY - B, 2 * A, 2 * B)
        else:
            fb = lab.s.Shapes.BuildFreeform(0, *BEZ[0])
            fb.AddNodes(1, 1, *BEZ[1], *BEZ[2], *BEZ[3])     # msoSegmentCurve, msoEditingCorner
            e = fb.ConvertToShape()
        e.Fill.Visible = 0; e.Line.Weight = 1; e.Name = "TARGET"
        return e

    targets = [("ellipse", ell_target, ANG), ("bezier", bez_target, [0.2, 0.5, 0.8])]

    # 1. line end handle
    want = lambda k: not ONLY or k in ONLY
    for tname, tfun, params in (targets if want("line") else []):
        for a in params:
            new_target(tname)
            q, (X1, Y1) = tfun(a)
            ln = lab.s.Shapes.AddLine(40, 40, 90, 60); ln.Select(); time.sleep(0.5)
            _, e0 = line_ends(ln)
            # walk the end to 40 px short of the target first, then the slow approach
            drag(px(e0[0]), py(e0[1]), X1 - 40, Y1 - 25, steps=40, dt=0.01)
            ln.Select(); time.sleep(0.3)
            _, e1 = line_ends(ln)
            drag(px(e1[0]), py(e1[1]), X1, Y1)
            _, e2 = line_ends(ln)
            res.append(record("line_end", tname, pt_of(X1, Y1), e2))

    # 2. Edit Points node of an open freeform (2 nodes)
    for tname, tfun, params in (targets if want("node") else []):
        for a in params:
            new_target(tname)
            q, (X1, Y1) = tfun(a)
            fb = lab.s.Shapes.BuildFreeform(0, 40, 500); fb.AddNodes(0, 0, 120, 520)
            ff = fb.ConvertToShape(); ff.Fill.Visible = 0; ff.Line.Weight = 2; ff.Select(); time.sleep(0.6)
            mouse.right_click(coords=(int(px(80)), int(py(510)))); time.sleep(1.0)
            found = [c for d in Desktop(backend="uia").windows()
                     for c in d.descendants(control_type="MenuItem") if c.window_text() == "Edit Points"]
            if not found:
                res.append(dict(subject="edit_points_node", target=tname, error="no Edit Points menu"))
                u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); continue
            found[0].click_input(); time.sleep(1.0)
            NL = ff.Nodes.Count; n = ff.Nodes.Item(NL).Points; X0, Y0 = float(n[0][0]), float(n[0][1])
            drag(px(X0), py(Y0), X1, Y1)
            n2 = ff.Nodes.Item(ff.Nodes.Count).Points
            first = ff.Nodes.Item(1).Points
            r = record("edit_points_node", tname, pt_of(X1, Y1), np.array([float(n2[0][0]), float(n2[0][1])]))
            r["nodes_after"] = ff.Nodes.Count; r["first_node"] = [float(first[0][0]), float(first[0][1])]
            res.append(r)
            u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.3)

    # 3. straight connector end
    for a in (ANG if want("connector") else []):
        new_target("ellipse")
        q, (X1, Y1) = ell_target(a)
        cn = lab.s.Shapes.AddConnector(1, 40, 40, 90, 60); cn.Select(); time.sleep(0.5)
        _, e0 = line_ends(cn)
        drag(px(e0[0]), py(e0[1]), X1, Y1, steps=80)
        _, e2 = line_ends(cn)
        r = record("connector_end", "ellipse", pt_of(X1, Y1), e2)
        r["end_connected"] = bool(cn.ConnectorFormat.EndConnected)
        if r["end_connected"]: r["end_site"] = cn.ConnectorFormat.EndConnectionSite
        res.append(r)

    # 4. small circle moved bodily; its centre released near the outline
    for a in (ANG if want("circle") else []):
        new_target("ellipse")
        q, (X1, Y1) = ell_target(a)
        c = lab.s.Shapes.AddShape(9, 40, 40, 16, 16); c.Fill.Visible = -1
        time.sleep(0.3)
        drag(px(48), py(48), X1, Y1, steps=80)
        got = np.array([c.Left + c.Width / 2, c.Top + c.Height / 2])
        res.append(record("circle_centre", "ellipse", pt_of(X1, Y1), got))

    out["drags"] = res
finally:
    json.dump(out, open(OUTF, "w"), indent=1, default=str)
    lab.close()
