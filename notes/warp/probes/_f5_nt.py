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
FAST = False          # shorter waits: poll for Graph's window, quicker drags (set by the probe's --fast flag)


def W(slow, fast):
    time.sleep(fast if FAST else slow)


def drag(x0, y0, x1, y1, steps=60, dwell=0.0):
    """Guarded drag; in FAST mode 15 steps and short settles (the edge stop, snapping and the clamp do not
    depend on drag speed)."""
    if not FAST: return H.gdrag(x0, y0, x1, y1, steps=steps)
    H.guard(x0, y0); u = H.u
    u.SetCursorPos(int(x0), int(y0)); time.sleep(0.15); u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.2)
    n = 15
    for k in range(1, n + 1):
        u.SetCursorPos(int(round(x0 + (x1 - x0) * k / n)), int(round(y0 + (y1 - y0) * k / n))); time.sleep(0.015)
    if dwell:                                  # let smart guides settle: nudge and wait before release
        u.SetCursorPos(int(x1) + 1, int(y1)); time.sleep(0.1); u.SetCursorPos(int(x1), int(y1)); time.sleep(dwell)
    time.sleep(0.2); u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.3)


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


def bar_drag(idx, x_release, x_press=None, y_release=None, steps=60, jit=None):
    """Select East bar `idx` (sorted top to bottom) with the recipe's three clicks, then drag its end.
    jit = (dx, dy, f): press dx, dy px off the bar end (third click and drag), select clicks at fraction f of the bar."""
    a = H.grab("nt_bd")
    bs = H.screen_bars(a)
    if bs:                                                   # bars share the axis; legend keys do not
        x0 = min(b["left"] for b in bs); bs = [b for b in bs if b["left"] <= x0 + 2]
    bs = sorted(bs, key=lambda b: b["yc"]); b = bs[idx]
    y = int(round(b["yc"])); xm = (b["left"] + b["right"]) // 2
    dx, dy = 0, 0
    if jit: dx, dy = jit[0], jit[1]; xm = b["left"] + int(round((b["right"] - b["left"]) * jit[2]))
    # gaps stay above the double-click time, or Graph opens Format Data Point
    H.gclick(xm, y); W(1.5, 0.7); H.gclick(xm, y); W(1.5, 0.7); H.gclick(b["right"] - 1 + dx, y + dy); W(1.5, 0.7)
    xp = (b["right"] if x_press is None else x_press) + dx
    drag(xp, y + dy, x_release, (y if y_release is None else y_release) + dy, steps=steps); W(2, 0.5)
    b = dict(b, press=(xp, y + dy), select_x=xm)
    return b


def rects():
    return {c: rr for h, c, rr in graph_child() if c in ("GRAPH:", "GRAPH9")}


def activate(sh):
    H.focus(); sh.OLEFormat.DoVerb(1)
    if FAST:
        t0 = time.time()
        while "GRAPH:" not in rects() and time.time() - t0 < 6: time.sleep(0.1)
        time.sleep(0.4); H.hide_datasheets(); time.sleep(0.2)
    else:
        time.sleep(3); H.hide_datasheets(); time.sleep(0.8)
    H.focus()


def refresh(sh):
    """Activate and leave, so the slide picture is redrawn."""
    if not FAST: return H.refresh(sh)
    activate(sh); H.esc(); H.esc()


def inplace_resize(x_release, jit=None):
    """Drag the right-middle handle of Graph's in-place hatched border to x_release (absolute).
    jit = (fx, fy) in [0, 1]: press at that point of the handle's measured box (default: its centre row)."""
    r = rects(); a = H.grab("nt_rs")
    x0, y0, x1, y1 = r["GRAPH9"]; ym = (y0 + y1) // 2
    row = a[ym, x1 - 8:x1 + 2].mean(1)
    xs = [x1 - 8 + i for i, v in enumerate(row) if v < 60]
    p = (xs[0] + xs[-1]) // 2 if xs else x1 - 3
    col = a[ym - 8:ym + 9, p].mean(1) if xs else []
    ys = []                                  # the unbroken dark run through the centre row: the 5x5 handle
    if len(col) and col[8] < 60:            # (the hatching resumes after one blank row above and below it)
        lo_ = hi_ = 8
        while lo_ > 0 and col[lo_ - 1] < 60: lo_ -= 1
        while hi_ < len(col) - 1 and col[hi_ + 1] < 60: hi_ += 1
        ys = [ym - 8 + lo_, ym - 8 + hi_]
    box = (xs[0], ys[0], xs[-1], ys[-1]) if xs and ys else (p, ym, p, ym)       # the handle's dark square, px
    if jit:                                  # jit = (fx, fy) in [0, 1]: press at that point of the handle's box
        px_, py_ = int(round(box[0] + jit[0] * (box[2] - box[0]))), int(round(box[1] + jit[1] * (box[3] - box[1])))
    else: px_, py_ = p, ym
    drag(px_, py_, x_release, py_, steps=50); W(2, 0.6)
    return dict(rects(), press=(px_, py_), handle=box)
