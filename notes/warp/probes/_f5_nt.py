"""Helpers for the no-typing screen-lock experiments: attach to a probe presentation that stays open between
short scripts. `new()` creates it (name saved to f5_nt_state.json); `attach()` returns (app, pres, win, sh)."""
import ctypes, json, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import win32gui, win32con
import win32com.client as wc
from pywinauto import Desktop
import _f5_lock as H
from _f5_common import getm as _g

STATE = "f5_nt_state.json"


def g(o, name, *a):
    if not hasattr(o, "_oleobj_"): o = wc.Dispatch(o)
    return _g(o, name, *a)


def put(o, name, v): H.put(o, name, v)


def find_hwnd(pname):
    t = pname.split(".")[0]
    return [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle


def new(rect=None):
    from warplab import Lab
    lab = Lab(visible=True)
    win = lab.p.Windows(1); win.Activate()
    hw = find_hwnd(lab.p.Name)
    win32gui.ShowWindow(hw, win32con.SW_RESTORE); time.sleep(0.5)
    x, y, w, h = rect or (-400, 0, H.SW + 800, H.SH - 40)
    win32gui.MoveWindow(hw, x, y, w, h, True); time.sleep(1.0)
    H.HWND = hw; H.focus(); win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.8)
    json.dump(dict(name=lab.p.Name, hwnd=hw), open(STATE, "w"))
    return lab, win, hw


def attach():
    st = json.load(open(STATE))
    app = wc.Dispatch("PowerPoint.Application")
    pres = app.Presentations(st["name"])
    win = pres.Windows(1)
    H.HWND = st["hwnd"]
    sh = None
    for s in pres.Slides(1).Shapes:
        if s.Type == 7: sh = s
    return app, pres, win, sh


def pxf(win): return (lambda v: win.PointsToScreenPixelsX(v)), (lambda v: win.PointsToScreenPixelsY(v))


def graph_child():
    """The in-place Graph window (a descendant of the PowerPoint frame whose class is not PowerPoint's)."""
    found = []
    def cb(h, _):
        c = win32gui.GetClassName(h)
        if win32gui.IsWindowVisible(h): found.append((h, c, win32gui.GetWindowRect(h)))
    win32gui.EnumChildWindows(H.HWND, cb, None)
    return found


def bar_drag(idx, x_release, x_press=None, y_release=None, steps=60):
    """Select East bar `idx` (sorted top to bottom) with the recipe's three clicks, then drag its end."""
    a = H.grab("nt_bd")
    bs = H.screen_bars(a)
    if bs:                                                   # bars share the axis; legend keys do not
        x0 = min(b["left"] for b in bs); bs = [b for b in bs if b["left"] <= x0 + 2]
    bs = sorted(bs, key=lambda b: b["yc"]); b = bs[idx]
    y = int(round(b["yc"])); xm = (b["left"] + b["right"]) // 2
    H.gclick(xm, y); time.sleep(1.5); H.gclick(xm, y); time.sleep(1.5); H.gclick(b["right"] - 1, y); time.sleep(1.5)
    xp = b["right"] if x_press is None else x_press
    H.gdrag(xp, y, x_release, y if y_release is None else y_release, steps=steps); time.sleep(2)
    return b


def rects():
    return {c: rr for h, c, rr in graph_child() if c in ("GRAPH:", "GRAPH9")}


def activate(sh):
    H.focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); H.hide_datasheets(); time.sleep(0.8); H.focus()


def inplace_resize(x_release):
    """Drag the right-middle handle of Graph's in-place hatched border to x_release (absolute)."""
    r = rects(); a = H.grab("nt_rs")
    x0, y0, x1, y1 = r["GRAPH9"]; ym = (y0 + y1) // 2
    row = a[ym, x1 - 8:x1 + 2].mean(1)
    xs = [x1 - 8 + i for i, v in enumerate(row) if v < 60]
    p = (xs[0] + xs[-1]) // 2 if xs else x1 - 3
    H.gdrag(p, ym, x_release, ym, steps=50); time.sleep(2)
    return rects()
