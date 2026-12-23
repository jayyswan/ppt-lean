"""Helpers for the screen-locked Graph probes (from probe_f5_endtoend.py). Set `H.HWND` before use."""
import ctypes, os, time
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
from scipy import ndimage
import win32gui, win32con
from PIL import ImageGrab
from pywinauto import Desktop
import probe_svgfill as P
from _f5_drag import drag, click

u = ctypes.windll.user32
SW, SH = u.GetSystemMetrics(0), u.GetSystemMetrics(1)
COL = np.array([21, 96, 130])
HWND = None


def put(o, name, v):
    oo = getattr(o, "_oleobj_", o); oo.Invoke(oo.GetIDsOfNames(name), 0, 4, 0, v)


def focus():
    fg = lambda: win32gui.GetAncestor(win32gui.GetForegroundWindow(), 2)
    if fg() != HWND:
        Desktop(backend="uia").window(handle=HWND).set_focus(); time.sleep(0.8)
    if fg() != HWND:
        raise RuntimeError(f"PowerPoint not in front: foreground is {win32gui.GetWindowText(fg())!r}")


def guard(x, y):
    focus()
    root = win32gui.GetAncestor(win32gui.WindowFromPoint((int(x), int(y))), 2)
    if root != HWND:
        raise RuntimeError(f"point {(x, y)} is over {win32gui.GetWindowText(root)!r}, not PowerPoint")


def gclick(x, y): guard(x, y); click(x, y)
def gdrag(x0, y0, x1, y1, **k): guard(x0, y0); drag(x0, y0, x1, y1, **k)


def esc():
    focus(); u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.6)


def hide_datasheets():
    hs = []
    def cb(h, _):
        if win32gui.GetWindowText(h).endswith("Datasheet") and win32gui.IsWindowVisible(h): hs.append(h)
    win32gui.EnumWindows(cb, None)
    try: win32gui.EnumChildWindows(HWND, cb, None)
    except Exception: pass
    for h in hs: win32gui.ShowWindow(h, win32con.SW_HIDE)
    return len(hs)


def grab(tag):
    img = ImageGrab.grab((0, 0, SW, SH)); img.save(os.path.join(P.OUT, f"f5_{tag}.png"))
    return np.asarray(img.convert("RGB")).astype(int)


def screen_bars(a):
    lab_, n = ndimage.label(np.abs(a - COL).max(2) <= 10)
    bs = []
    for i, sl in enumerate(ndimage.find_objects(lab_)):
        h, w = sl[0].stop - sl[0].start, sl[1].stop - sl[1].start
        if h >= 8 and w >= 6 and h < 80:
            bs.append(dict(left=sl[1].start, right=sl[1].stop - 1, top=sl[0].start, bottom=sl[0].stop - 1, h=h, w=w,
                           yc=(sl[0].start + sl[0].stop - 1) / 2))
    if bs:
        hm = np.median([b["h"] for b in bs]); bs = [b for b in bs if abs(b["h"] - hm) <= 4]
    return bs


def marker_px(a, x0, y0, r=120):
    """Top-left of the red marker, searched only within r px of its expected screen position."""
    X0, Y0_ = max(int(x0) - r, 0), max(int(y0) - r, 0)
    sub = a[Y0_:int(y0) + r, X0:int(x0) + r]
    m = (sub[..., 0] > 230) & (sub[..., 1] < 30) & (sub[..., 2] < 30)
    ys, xs = np.nonzero(m)
    return (int(X0 + xs.min()), int(Y0_ + ys.min())) if len(xs) else None


def lagrange(X, Y):
    n = len(X); A = [[Fr(x) ** k for k in range(n - 1, -1, -1)] for x in X]
    b = [Fr(y) if isinstance(y, Fr) else Fr(str(y)) for y in Y]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[p] = A[p], A[i]; b[i], b[p] = b[p], b[i]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i] / A[i][i]; A[r] = [a - f * c for a, c in zip(A[r], A[i])]; b[r] -= f * b[i]
    return [b[i] / A[i][i] for i in range(n)]


def flatten(sr):
    res = []
    for i in range(1, sr.Count + 1):
        s = sr.Item(i)
        if s.Type == 6:
            try: res += flatten(s.Ungroup())
            except Exception: res.append(s)
        else: res.append(s)
    return res


def bake(lab, sh):
    for k in range(6):
        try:
            sh.Copy(); time.sleep(0.6); pic = lab.s.Shapes.PasteSpecial(2)(1); break
        except Exception: time.sleep(0.8)
    else: raise RuntimeError("paste failed")
    pic.Left, pic.Top = sh.Left, sh.Top
    size = (pic.Width, pic.Height)
    parts = flatten(pic.Ungroup())
    info = []
    for p in parts:
        try: fv, rgb = p.Fill.Visible, p.Fill.ForeColor.RGB
        except Exception: fv, rgb = 0, None
        info.append(dict(shape=p, L=p.Left, T=p.Top, W=p.Width, H=p.Height, fill=bool(fv), rgb=rgb))
    return size, parts, info


def seven(info, horizontal):
    big = [d for d in info if d["fill"] and (d["H"] > 4 if horizontal else d["W"] > 4)]
    cnt = Counter(d["rgb"] for d in big)
    rgb = next((c for c, n in cnt.items() if n == 7), None)
    return [d for d in big if d["rgb"] == rgb]


def refresh(sh):
    focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); hide_datasheets(); esc(); esc(); time.sleep(0.8)


