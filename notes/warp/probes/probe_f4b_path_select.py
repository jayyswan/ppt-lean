"""Batch 2, F4b: with the Animations tab active, click the motion path curve (selects the path) and the
end ghost; Ctrl+C / Ctrl+V; record selection, clipboard formats and what is pasted.
Usage: py probe_f4b_path_select.py -> f4b_path_select.json. Takes the screen."""
import ctypes, json, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import win32clipboard as wcb
from pywinauto import Desktop, mouse, keyboard
from warplab import Lab

lab = Lab(visible=True); out = {}
def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)
def clip():
    fm = []
    wcb.OpenClipboard()
    try:
        f = 0
        while True:
            f = wcb.EnumClipboardFormats(f)
            if not f: break
            try: fm.append(wcb.GetClipboardFormatName(f))
            except Exception: fm.append(str(f))
    finally: wcb.CloseClipboard()
    return fm
def clear():
    wcb.OpenClipboard(); wcb.EmptyClipboard(); wcb.CloseClipboard()
def sel_info():
    sel = lab.app.ActiveWindow.Selection; r = dict(type=sel.Type)
    try: r["shapes"] = [sel.ShapeRange(i).Name for i in range(1, sel.ShapeRange.Count + 1)]
    except Exception: pass
    return r
try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3; w = uiwin(); w.set_focus(); time.sleep(1)
    win.ViewType = 9; win.View.ZoomToFit = True; time.sleep(0.6)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    s = lab.s; tri = s.Shapes.AddShape(8, 80, 220, 90, 70); tri.Name = "TRI"
    seq = s.TimeLine.MainSequence
    mp = seq.AddEffect(tri, 127, 0, 1); mp.Behaviors(1).MotionEffect.Path = "M 0 0 C 0.15 -0.25 0.35 0.25 0.45 0.05 E"
    seq.AddEffect(tri, 15, 0, 2)
    tabs = [t for t in w.descendants(control_type="TabItem") if t.window_text() == "Animations"]
    out["animations_tab_found"] = bool(tabs)
    if tabs: tabs[0].click_input(); time.sleep(1.0)
    pts = {"path_mid": (125 + 0.24375 * 960, 255 + 0.00625 * 540), "end_ghost_centre": (125 + 0.45 * 960, 255 + 0.05 * 540)}
    for name, (X, Y) in pts.items():
        mouse.click(coords=(int(px(X)), int(py(Y)))); time.sleep(0.8)
        r = dict(click_pt=(X, Y), selection=sel_info())
        from PIL import ImageGrab
        import os, tempfile
        shot = os.path.join(tempfile.gettempdir(), "svgfill", f"f4b_{name}.png")
        ImageGrab.grab((int(px(40)), int(py(120)), int(px(760)), int(py(420))), all_screens=True).save(shot); r["shot"] = shot
        clear(); keyboard.send_keys("^c"); time.sleep(0.8); r["clipboard"] = clip()
        n0 = s.Shapes.Count; e0 = seq.Count
        keyboard.send_keys("^v"); time.sleep(1.2)
        r["pasted"] = [(s.Shapes(i).Name, s.Shapes(i).Type, round(s.Shapes(i).Left, 2), round(s.Shapes(i).Top, 2), round(s.Shapes(i).Rotation, 2)) for i in range(n0 + 1, s.Shapes.Count + 1)]
        r["effects_before_after"] = (e0, seq.Count)
        for i in range(s.Shapes.Count, n0, -1): s.Shapes(i).Delete()
        # right-click menu at that point
        allitems = lambda: [c.window_text() for d in Desktop(backend="uia").windows() for c in d.descendants(control_type="MenuItem")]
        base = set(allitems())
        mouse.click(coords=(int(px(X)), int(py(Y)))); time.sleep(0.6)
        mouse.right_click(coords=(int(px(X)), int(py(Y)))); time.sleep(1.2)
        r["context_menu"] = [t for t in allitems() if t not in base]
        keyboard.send_keys("{ESC}"); time.sleep(0.5)
        out[name] = r; print(name, r)
finally:
    json.dump(out, open("f4b_path_select.json", "w"), indent=1, default=str); lab.close()
