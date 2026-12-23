"""Batch 2, F5 screen-lock test A: clamp Microsoft Graph column drags at the screen's bottom edge.

Runs Graph in its own window (verb Open), moved partly below the screen like the browser window in the
user's screen-snap deck. (In-place activation was abandoned: PowerPoint repositions the in-place window
after the frame is moved, and draws it at a different scale from the slide.)

Graph chart at its native size, PowerPoint at 100 % zoom, Graph activated in place. The window is moved
down so the bottom screen edge cuts the in-place columns at about level 4.3. Columns 1, 2, 4, 5 (value 5)
are each selected as a point and their top handle dragged down past the screen; the cursor stops on the
last row. All four must store the same value. Control: one drag released at a row above the edge.
Every click and drag is guarded: PowerPoint must be the foreground window and the press point must lie
over the probe's window, or the script stops without clicking.

Bars are found as connected regions of the column fill colour (RGB 21, 96, 130) on a screenshot; the
in-place rendering is the larger of the two renderings on screen (the in-place view is drawn about 1.28x
the slide view at 125 % display scaling, since Graph is a DPI-unaware OLE server).

Usage: py probe_f5_screenlock_a.py -> f5_screenlock_a.json, screenshots %TEMP%\\svgfill\\f5_lockA_*.png
"""
import ctypes, json, os, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import numpy as np
from scipy import ndimage
import win32gui, win32con
from PIL import ImageGrab
from pywinauto import Desktop
from warplab import Lab
import probe_svgfill as P
from _f5_drag import drag, click

u = ctypes.windll.user32
SW, SH = u.GetSystemMetrics(0), u.GetSystemMetrics(1)
Y = [5, 5, 3, 5, 5, 2, 1]
LEVEL = 3.6
COL = np.array([21, 96, 130])
lab = Lab(visible=True); out = dict(screen=(SW, SH), y=Y, target_level=LEVEL)
HWND = None
PPT = None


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
        raise RuntimeError(f"point {(x, y)} is over {win32gui.GetWindowText(root)!r}, not the probe window")


def gclick(x, y): guard(x, y); click(x, y)
def gdrag(x0, y0, x1, y1, **k): guard(x0, y0); drag(x0, y0, x1, y1, **k)


def esc():
    focus(); u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.6)


def bars(tag):
    """In-place columns: the 7 largest connected regions of the fill colour inside the probe window."""
    r = win32gui.GetWindowRect(HWND)
    box = (max(r[0], 0), max(r[1], 0), min(r[2], SW), min(r[3], SH))
    img = ImageGrab.grab(box, all_screens=True); img.save(os.path.join(P.OUT, f"f5_lockA_{tag}.png"))
    a = np.asarray(img.convert("RGB")).astype(int)
    m = (np.abs(a - COL).max(2) <= 10)
    lab_, n = ndimage.label(m)
    objs = ndimage.find_objects(lab_)
    comps = []
    for i, sl in enumerate(objs):
        h, w = sl[0].stop - sl[0].start, sl[1].stop - sl[1].start
        area = int((lab_[sl] == i + 1).sum())
        if w >= 30 and h >= 20:
            comps.append(dict(x=box[0] + (sl[1].start + sl[1].stop - 1) / 2, top=box[1] + sl[0].start,
                              bottom=box[1] + sl[0].stop - 1, w=w, h=h, area=area))
    if not comps: return []
    wmed = np.median([c["w"] for c in comps])
    comps = [c for c in comps if abs(c["w"] - wmed) <= 4]
    return sorted(comps, key=lambda c: c["x"])


def scale_from(b):
    """px per unit and row of level 0 from bars matched to Y in x order (needs all 7)."""
    if len(b) != 7: raise RuntimeError(f"expected 7 bars, got {len(b)}: {[(round(c['x']), c['top']) for c in b]}")
    k, c0 = np.polyfit(np.array(Y, float), np.array([c["top"] for c in b], float), 1)
    resid = float(np.abs(k * np.array(Y) + c0 - np.array([c["top"] for c in b])).max())
    return -k, c0, resid


try:
    win = lab.p.Windows(1); win.Activate()
    t = lab.p.Name.split(".")[0]
    HWND = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
    win32gui.ShowWindow(HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(HWND, 0, 0, SW, SH, True); time.sleep(0.8)
    focus()
    win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.6)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    sh = lab.s.Shapes.AddOLEObject(Left=40, Top=20, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
    ds.Cells.ClearContents(); ds.Cells(1, 2).Value = "y"
    for i, y in enumerate(Y): ds.Cells(i + 2, 1).Value = i + 1; ds.Cells(i + 2, 2).Value = y
    app.PlotBy = 2; ch.ChartType = 51
    PPT = HWND
    sh.OLEFormat.DoVerb(2); time.sleep(4)                 # Open: Graph in its own window
    gw = [w for w in Desktop(backend="uia").windows() if "Microsoft Graph" in w.window_text() or w.window_text().startswith("Chart in")]
    out["graph_windows"] = [w.window_text() for w in Desktop(backend="uia").windows() if "Graph" in w.window_text()]
    if not gw: raise RuntimeError(f"no Graph window: {out['graph_windows']}")
    HWND = gw[0].handle
    win32gui.ShowWindow(HWND, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(HWND, 100, 0, 1500, 1000, True); time.sleep(1.0)
    focus()
    kids = []
    win32gui.EnumChildWindows(HWND, lambda h, _: kids.append(h) if win32gui.GetWindowText(h).endswith("Datasheet") else None, None)
    for h in kids: win32gui.ShowWindow(h, win32con.SW_MINIMIZE)
    time.sleep(1.0); out["datasheet_closed"] = len(kids)
    out["datasheet_still_readable"] = ds.Cells(2, 2).Value
    b0 = bars("0"); out["bars0"] = b0
    ppu, row0, resid = scale_from(b0)
    row_level = row0 - LEVEL * ppu
    dy = int(round((SH - 1) - row_level))
    out.update(px_per_unit=ppu, row_level0=row0, fit_resid=resid, dy=dy)
    print("ppu", ppu, "resid", resid, "row of level", row_level, "dy", dy, flush=True)
    if dy <= 0: raise RuntimeError("level already below the screen")
    r = win32gui.GetWindowRect(HWND)
    win32gui.MoveWindow(HWND, r[0], r[1] + dy, r[2] - r[0], r[3] - r[1], True); time.sleep(1.0)
    out["window_after_move"] = win32gui.GetWindowRect(HWND)
    focus()
    b1 = [c for c in bars("1moved")]
    out["bars1"] = b1
    tops5 = [c["top"] for c in b1 if c["top"] < SH - 1]
    out["edge_level_predicted"] = LEVEL
    print("bars after move", [(round(c["x"]), c["top"], c["h"]) for c in b1], flush=True)
    if len(b1) < 4: raise RuntimeError("columns not visible after the move")
    # map columns by x to the 7 categories using the pre-move x positions (window moved only vertically)
    xs0 = [c["x"] for c in b0]
    res = []
    for k in (0, 1, 3, 4):
        b = bars(f"pre{k}"); c = min(b, key=lambda c: abs(c["x"] - xs0[k]))
        bx, top = int(c["x"]), int(c["top"])
        yclick = min(top + 10, SH - 70)
        gclick(bx, yclick); time.sleep(1.5); gclick(bx, yclick); time.sleep(1.5); gclick(bx, top + 2); time.sleep(1.5)
        gdrag(bx, top, bx, SH + 300, steps=60)
        cur = win32gui.GetCursorPos()
        vals = [ds.Cells(i, 2).Value for i in range(2, 9)]
        res.append(dict(column=k + 1, press=(bx, top), cursor_at_release=cur, value=vals[k], all=vals))
        print(res[-1], flush=True)
    out["clamped"] = res
    # control: a drag released above the edge (not clamped), on column 4 again
    b = bars("prectl"); c = min(b, key=lambda c: abs(c["x"] - xs0[2])); bx, top = int(c["x"]), int(c["top"])
    yclick = min(top + 10, SH - 70)
    if top < SH - 40:
        gclick(bx, yclick); time.sleep(1.5); gclick(bx, yclick); time.sleep(1.5); gclick(bx, top + 2); time.sleep(1.5)
        gdrag(bx, top, bx, top - 37, steps=40)
        out["control"] = dict(column=3, press=(bx, top), release_row=top - 37, value=ds.Cells(4, 2).Value)
        print("control", out["control"], flush=True)
    bars("2after")
finally:
    json.dump(out, open("f5_screenlock_a.json", "w"), indent=1, default=str)
    try:
        out["final_values"] = [ds.Cells(i, 2).Value for i in range(2, 9)]
        json.dump(out, open("f5_screenlock_a.json", "w"), indent=1, default=str)
    except Exception: pass
    try:
        if HWND and HWND != PPT: win32gui.PostMessage(HWND, win32con.WM_CLOSE, 0, 0); time.sleep(2)
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
