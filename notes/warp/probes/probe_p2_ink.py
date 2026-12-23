"""Probe P2 ink: draw a ring with each Draw-tab pen using real mouse drags; export the ink shape as EMF; report
whether it is vector (FillPath polygons) or raster, and for vector strokes the thickness vs tangent direction.
Takes screen and mouse. Own presentation."""
import time, ctypes, json, math, os, tempfile
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import numpy as np
from pywinauto import Desktop
from warplab import Lab
from emfparse import dissect, summary
lab = Lab(visible=True); u = ctypes.windll.user32; out = {}; T = tempfile.gettempdir()
def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)
def ring(cx, cy, R, n=140):
    u.SetCursorPos(int(cx + R), int(cy)); time.sleep(0.3); u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.2)
    for k in range(1, n + 1):
        a = 2 * math.pi * k / n; u.SetCursorPos(int(round(cx + R * math.cos(a))), int(round(cy + R * math.sin(a)))); time.sleep(0.012)
    time.sleep(0.2); u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.6)
try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3; uiwin().set_focus(); time.sleep(1)
    w = uiwin().wrapper_object()
    [t for t in w.descendants(control_type="TabItem") if t.window_text() == "Draw"][0].select(); time.sleep(1.2)
    pens = [c for c in uiwin().wrapper_object().descendants(control_type="SplitButton")
            if c.window_text().split(":")[0] in ("Pen", "Pencil", "Highlighter", "Fountain Pen", "Brush Pen")]
    names = [c.window_text() for c in pens]; print(names)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    cx, cy = px(480), py(270)
    for nm in names:
        for s in list(lab.s.Shapes): s.Delete()
        b = [c for c in uiwin().wrapper_object().descendants(control_type="SplitButton") if c.window_text() == nm][0]
        b.click_input(); time.sleep(0.7)
        ring(cx, cy, 140)
        u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.6)       # Esc: leave pen mode
        shp = [s for s in lab.s.Shapes]
        rec = dict(n_shapes=len(shp), types=[s.Type for s in shp])
        if shp:
            p = os.path.join(T, "p2ink_" + nm.split(":")[0].replace(" ", "") + ".emf")
            if os.path.exists(p): os.remove(p)
            try:
                shp[0].Export(p, 5); data = open(p, "rb").read(); d = dissect(data)
                rec.update(size=len(data), emfp=d["emfp"], summary=summary(d), path_sizes=[len(x) for x in d["paths"]][:6])
            except Exception as e: rec["err"] = repr(e)[:80]
        try:
            from PIL import Image
            pp = os.path.join(T, "p2ink_slide.png"); lab.s.Export(pp, "PNG", 5760, 3240)
            im = np.array(Image.open(pp).convert("RGB")).astype(int)
            ink = (np.abs(im - 255).sum(2) > 60)
            sc = 5760 / 960.0                                   # px per pt
            ccx, ccy = win.PointsToScreenPixelsX(480), win.PointsToScreenPixelsY(270)
            # ring centre in slide px: use ink centroid
            ys, xs = np.nonzero(ink); mx, my = xs.mean(), ys.mean()
            th = []
            for deg in range(0, 360, 10):
                a = math.radians(deg); rs = np.arange(0, 1400, 0.5)
                X = np.clip((mx + rs * math.cos(a)).astype(int), 0, 5759); Y = np.clip((my + rs * math.sin(a)).astype(int), 0, 3239)
                on = ink[Y, X]
                idx = np.nonzero(on)[0]
                th.append(round((idx.max() - idx.min()) * 0.5 / sc * 1.0, 3) if len(idx) else 0)   # radial extent in pt
            rec["radial_extent_pt_by_10deg"] = th
            rec["extent_min_max_mean"] = (min(th), max(th), round(sum(th) / len(th), 3))
        except Exception as e: rec["render_err"] = repr(e)[:80]
        out[nm] = rec; print(nm, rec.get("extent_min_max_mean"), rec.get("types"), rec.get("emfp"), rec.get("summary", {}).get("bitmaps") if rec.get("summary") else "")
finally:
    json.dump(out, open("p2_ink.json", "w"), indent=1, default=str)
    lab.close()
