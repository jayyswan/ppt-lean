"""Batch 2, F5 check 1, remaining case in the current Graph engine: drag the top of a selected 2-D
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
MODES = sys.argv[1:] or ["edit", "open"]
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


lab = Lab(visible=True); out = dict(y=Y)
try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3; time.sleep(1); win.View.ZoomToFit = True; time.sleep(0.5)
    for mode in MODES:
        rec = {}
        sh, ch, ds = graph_xy(lab, Y, box=(120, 60, 700, 440), chart_type=51)
        before = [ds.Cells(r, 2).Value for r in range(2, 9)]
        rec["before"] = before
        if mode == "edit":
            sh.OLEFormat.DoVerb(1); time.sleep(3)
            px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
            box = (px(sh.Left), py(sh.Top), px(sh.Left + sh.Width), py(sh.Top + sh.Height))
        else:
            sh.OLEFormat.DoVerb(2); time.sleep(4)
            ws = [w for w in Desktop(backend="uia").windows() if "Graph" in w.window_text()]
            rec["graph_windows"] = [w.window_text() for w in ws]
            if not ws: rec["error"] = "no Graph window"; out[mode] = rec; continue
            gw = ws[0]; gw.set_focus(); time.sleep(1); r = gw.rectangle()
            box = (r.left, r.top, r.right, r.bottom)
        img = ImageGrab.grab(box, all_screens=True); img.save(os.path.join(P.OUT, f"f5_coldrag_{mode}_0.png"))
        bars = find_bars(img, box[:2]); rec["bars_px"] = bars
        if len(bars) < 4: rec["error"] = f"found {len(bars)} bars"; out[mode] = rec; print(mode, rec); continue
        bx, top, bot = bars[3]                                # 4th column (y = 4)
        mid = (top + bot) // 2
        click(bx, mid); time.sleep(1.5); click(bx, mid); time.sleep(1.5)   # series, then point
        click(bx, top + 2); time.sleep(1.5)                                # point stays selected; handles on top
        ImageGrab.grab(box, all_screens=True).save(os.path.join(P.OUT, f"f5_coldrag_{mode}_1sel.png"))
        rec["drags"] = []
        for dy0 in (0, 1, -1):                                             # press on the top handle row
            drag(bx, top + dy0, bx, top + dy0 - 50)
            v = [ds.Cells(r, 2).Value for r in range(2, 9)]
            rec["drags"].append(dict(press_dy=dy0, values=v))
            if v != before: break
        ImageGrab.grab(box, all_screens=True).save(os.path.join(P.OUT, f"f5_coldrag_{mode}_2after.png"))
        rec["after"] = [ds.Cells(r, 2).Value for r in range(2, 9)]
        rec["changed"] = rec["after"] != before
        out[mode] = rec; print(mode, rec)
        try:
            if mode == "open":
                u.keybd_event(0x12, 0, 0, 0); u.keybd_event(0x73, 0, 0, 0); u.keybd_event(0x73, 0, 2, 0); u.keybd_event(0x12, 0, 2, 0)  # Alt+F4
                time.sleep(2)
            win.Activate(); time.sleep(0.5); lab.s.Shapes(1).Delete() if lab.s.Shapes.Count else None
        except Exception as e:
            rec["cleanup"] = repr(e)[:100]
finally:
    json.dump(out, open("f5_graph_coldrag.json", "w"), indent=1, default=str)
    try: lab.close()
    except Exception as e: print("close", e)
