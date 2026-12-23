"""(helpers copied from probe_f5_graph_coldrag.py) Batch 2, F5 check 1, remaining case in the current Graph engine: drag the top of a selected 2-D
column (the classic Graph 97-2003 drag-to-edit gesture), both with Graph activated in place (verb
Edit) and in its own window (verb Open). Bars are found on a screenshot by colour; the point is
selected by two separate clicks; then the top edge is dragged up 50 px in 60 steps. The data sheet
is read back by COM. Screenshots in %TEMP%\\svgfill\\f5_coldrag_*.png.

Usage: py probe_f5_graph_coldrag.py [edit|open ...] -> f5_graph_coldrag.json. Takes the screen and mouse.
"""
import ctypes, json, os, sys, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import numpy as np
from PIL import ImageGrab
from pywinauto import Desktop
from warplab import Lab
import probe_svgfill as P
from _f5_common import graph_xy

u = ctypes.windll.user32
Y = [2, 5, 3, 4, 5, 2, 1]


def drag(x0, y0, x1, y1, steps=60, dt=0.03):
    u.SetCursorPos(int(x0), int(y0)); time.sleep(0.5); u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.5)
    for k in range(1, steps + 1):
        u.SetCursorPos(int(round(x0 + (x1 - x0) * k / steps)), int(round(y0 + (y1 - y0) * k / steps))); time.sleep(dt)
    time.sleep(0.5); u.mouse_event(4, 0, 0, 0, 0); time.sleep(1.0)


def click(x, y):
    u.SetCursorPos(int(x), int(y)); time.sleep(0.3); u.mouse_event(2, 0, 0, 0, 0); time.sleep(0.08)
    u.mouse_event(4, 0, 0, 0, 0)


def find_bars(img, origin):
    """Saturated non-grey pixels, grouped into column blobs by x-runs. Returns [(x_centre, top_y)]."""
    a = np.asarray(img.convert("RGB")).astype(int)
    sat = (a.max(2) - a.min(2) > 60) & (a.max(2) < 250)
    cols = np.where(sat.sum(0) > 15)[0]
    if len(cols) == 0: return []
    groups, g = [], [cols[0]]
    for c in cols[1:]:
        if c == g[-1] + 1: g.append(c)
        else: groups.append(g); g = [c]
    groups.append(g)
    bars = []
    for g in groups:
        if len(g) < 6: continue
        xc = int(np.mean(g)); rows = np.where(sat[:, xc])[0]
        bars.append((origin[0] + xc, origin[1] + int(rows.min()), origin[1] + int(rows.max())))
    return bars


