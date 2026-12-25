"""Degree > 6 trendline probe, phase B: Graph's Format Trendline dialog, spinner arrows only.

Setup by COM (a 10-point XY scatter and an order-6 polynomial trendline), then the dialog is opened on the
trendline (select it, Ctrl+1). With the mouse on the dialog's own controls only:
  B1  click the Order spinner's up arrow 5 times: does the order stop at 6?
  B2  pick Moving Average, click the Period up arrow to 9, pick Polynomial again: what does Order show?
      Then OK, and read the trendline back by COM.
Every click is guarded: it must land on the dialog window found in this run.

Usage: py probe_graph_order7_dialog.py [--dump] -> graph_order7_dialog.json (+ screenshots in the scratch dir)
"""
import ctypes, json, os, sys, time, re
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import win32gui, win32con, win32process
import win32com.client as wc
from PIL import ImageGrab
import _f5_nt as N
import _f5_lock as H
from _f5_common import getm, graph_xy

SCR = os.environ.get("PROBE_SCRATCH", ".")
Y = [2, 5, 3, 3, 5, 2, 1, 4, 6, 2]; X = list(range(1, 11))
u = ctypes.windll.user32
res = dict(x=X, y=Y, log=[])


def log(*a):
    s = " ".join(str(v) for v in a); print(s); res["log"].append(s)


def put(o, name, v): o._oleobj_.Invoke(o._oleobj_.GetIDsOfNames(name), 0, 4, 0, v)


def key(vk, mods=()):
    for m in mods: u.keybd_event(m, 0, 0, 0)
    u.keybd_event(vk, 0, 0, 0); u.keybd_event(vk, 0, 2, 0)
    for m in reversed(mods): u.keybd_event(m, 0, 2, 0)
    time.sleep(0.4)


def dialogs():
    out = []
    def cb(h, _):
        if win32gui.IsWindowVisible(h) and win32gui.GetClassName(h) in ("#32770", "bosa_sdm_XL9"): out.append(h)
    win32gui.EnumWindows(cb, None)
    return out


def esc_dlg(h):
    win32gui.PostMessage(h, win32con.WM_KEYDOWN, 0x1B, 0); win32gui.PostMessage(h, win32con.WM_KEYUP, 0x1B, 0)
    for _ in range(20):
        if not win32gui.IsWindow(h) or not win32gui.IsWindowVisible(h): return
        time.sleep(0.2)


def uia_dump(h):
    from pywinauto import Desktop
    w = Desktop(backend="uia").window(handle=h); out = []
    for c in w.descendants():
        ei = c.element_info
        try: val = c.get_value() if hasattr(c, "get_value") else None
        except Exception: val = None
        r = ei.rectangle
        out.append(dict(ct=ei.control_type, name=ei.name, val=val, rect=(r.left, r.top, r.right, r.bottom)))
    return out


def children(h):
    out = []
    def cb(c, _):
        try: cid = win32gui.GetDlgCtrlID(c)
        except Exception: cid = None
        out.append(dict(h=c, cls=win32gui.GetClassName(c), text=win32gui.GetWindowText(c), id=cid,
                        rect=win32gui.GetWindowRect(c), vis=bool(win32gui.IsWindowVisible(c))))
    win32gui.EnumChildWindows(h, cb, None)
    return out


def dclick(dlg, x, y):
    """Click (x, y) only if it is over the dialog found in this run."""
    root = win32gui.GetAncestor(win32gui.WindowFromPoint((int(x), int(y))), 2)
    if root != dlg: raise RuntimeError(f"point {(x, y)} is not over the trendline dialog")
    u.SetCursorPos(int(x), int(y)); time.sleep(0.15)
    u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.08); u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.45)


def shot(dlg, tag):
    r = win32gui.GetWindowRect(dlg); p = os.path.join(SCR, f"order7_{tag}.png")
    ImageGrab.grab(bbox=r, all_screens=True).save(p); return p


def tstate(t):
    out = {k: getm(t, k) for k in ("Type", "Order", "Period")}
    try:
        put(t, "DisplayEquation", True)
        lbl = wc.Dispatch(getm(t, "DataLabel")); put(lbl, "NumberFormat", "0.000000E+00")
        txt = getm(lbl, "Text"); out["label"] = txt
        pw = [int(p) if p else 1 for p in re.findall(r"x(\d*)", txt)]; out["degree_from_label"] = max(pw) if pw else 0
    except Exception as e: out["label"] = "ERR " + str(e)[:100]
    return out


N.FAST = True
lab, win, hw = N.new()
try:
    sh, ch, ds = graph_xy(lab, Y, X)
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    t = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Add", 3, 6))
    N.activate(sh); time.sleep(1)
    before = set(dialogs())
    gx0, gy0, gx1, gy1 = N.rects()["GRAPH:"]
    H.gclick(gx0 + 12, gy0 + 12); time.sleep(0.8)        # a blank corner of the chart area: Graph takes focus
    dlg = None                                          # cycle chart elements by keyboard until Ctrl+1 opens
    for i in range(14):                                 # Format Trendline (dialog title says what is selected)
        key(0x28); key(0x31, (0x11,)); time.sleep(1.2)
        new = [h for h in dialogs() if h not in before]
        ttl = [win32gui.GetWindowText(h) for h in new]; log("down x", i + 1, ttl)
        if any("Trendline" in t_ for t_ in ttl): dlg = [h for h in new if "Trendline" in win32gui.GetWindowText(h)][0]; break
        for h in new: esc_dlg(h)
    if dlg is None: raise RuntimeError("no Format Trendline dialog")
    log("new dialogs", [(h, win32gui.GetWindowText(h)) for h in new])
    _, pid = win32process.GetWindowThreadProcessId(dlg); res["dialog_title"] = win32gui.GetWindowText(dlg)
    res["uia_initial"] = uia_dump(dlg)
    kids = children(dlg); res["controls_initial"] = [{k: v for k, v in c.items() if k != "h"} for c in kids if c["vis"]]
    res["shot0"] = shot(dlg, "0")
    if "--dump" in sys.argv: raise SystemExit
    def ui(): return uia_dump(dlg)
    def find(ct, name, d=None):
        d = d or ui(); m = [c for c in d if c["ct"] == ct and c["name"] == name]; return m[0] if m else None
    def cclick(c, fx=0.5, fy=0.5):
        l, t_, r, b_ = c["rect"]; dclick(dlg, l + (r - l) * fx, t_ + (b_ - t_) * fy)
    cclick(find("TabItem", "Type")); time.sleep(0.6)
    res["uia_type"] = ui(); res["shot1"] = shot(dlg, "1_type")
    for c in res["uia_type"]: log(c)
    d0 = res["uia_type"]; so = find("Spinner", "Order:", d0); sp = find("Spinner", "Period:", d0)
    def vals():
        d = ui(); pv = {}
        for c in d:
            if c["ct"] == "Pane":
                cy = (c["rect"][1] + c["rect"][3]) / 2
                if so["rect"][1] <= cy <= so["rect"][3]: pv["order"] = c["name"]
                if sp["rect"][1] <= cy <= sp["rect"][3]: pv["period"] = c["name"]
        return pv
    def arrow(sp_, up=True):                 # the up/down arrows: the right 18 px of the spinner, upper/lower half
        l, t_, r, b_ = sp_["rect"]; dclick(dlg, r - 9, t_ + (b_ - t_) * (0.27 if up else 0.73))
    B = res["B"] = {}
    B["start"] = vals(); log("start", B["start"])
    B["B1_order_up"] = []
    for i in range(5): arrow(so); B["B1_order_up"].append(vals())
    log("B1 order up x5", B["B1_order_up"]); res["shot_b1"] = shot(dlg, "b1")
    B["B1b_order_down"] = []
    for i in range(6): arrow(so, False); B["B1b_order_down"].append(vals())
    log("B1b order down x6", B["B1b_order_down"])
    cclick(find("RadioButton", "Moving Average")); time.sleep(0.4); B["movavg"] = vals(); log("movavg", B["movavg"])
    B["B2_period_up"] = []
    for i in range(7): arrow(sp); B["B2_period_up"].append(vals())
    log("B2 period up x7", B["B2_period_up"]); res["shot_b2"] = shot(dlg, "b2_period9")
    cclick(find("RadioButton", "Polynomial")); time.sleep(0.4); B["back_to_poly"] = vals(); log("back to poly", B["back_to_poly"])
    res["shot_b2b"] = shot(dlg, "b2_poly")
    B["B3_order_up_again"] = []
    for i in range(3): arrow(so); B["B3_order_up_again"].append(vals())
    log("B3 order up x3", B["B3_order_up_again"])
    cclick(find("Button", "OK")); time.sleep(1.5)
    B["dialog_open_after_ok"] = bool(win32gui.IsWindow(dlg) and win32gui.IsWindowVisible(dlg))
    if B["dialog_open_after_ok"]:
        B["after_ok_msgs"] = [(h, win32gui.GetWindowText(h)) for h in dialogs()]; esc_dlg(dlg)
    time.sleep(0.5); H.esc(); H.esc(); time.sleep(0.8)
    tt = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Item", 1)); B["com_after"] = tstate(tt)
    log("COM after OK", B["com_after"])
finally:
    try:
        for h in dialogs():
            if h not in globals().get("before", set()): esc_dlg(h)
    except Exception: pass
    json.dump(res, open("graph_order7_dialog.json", "w"), indent=1, default=str)
    time.sleep(1); lab.close()
