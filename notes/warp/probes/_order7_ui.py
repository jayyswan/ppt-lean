"""Helpers for the order > 6 trendline probes (Graph dialog by UIA, guarded clicks). Import-safe: runs nothing."""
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


