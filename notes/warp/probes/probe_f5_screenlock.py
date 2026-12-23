"""Batch 2, F5 screen-lock test: does the user's screen-snap work on a Microsoft Graph column drag in PowerPoint?

The cursor cannot leave the screen, so a drag pushed past the screen's bottom edge stops on the last pixel
row. Test A: with Graph active in place and the PowerPoint window pushed partly below the screen, drag the
tops of three columns down into the edge; they must all store the same value, and the view must not
scroll. Test B: leave Graph, drag a PowerPoint rectangle's bottom handle into the same edge, bake the
chart (Paste Special EMF + Ungroup), and compare the edge level in slide geometry with the stored values.

Single monitor assumed (cursor clamps at the screen's last row). Snap to grid and to objects off.
Usage: py probe_f5_screenlock.py -> f5_screenlock.json, screenshots %TEMP%\\svgfill\\f5_lock_*.png.
Takes the screen and mouse; moves the PowerPoint window.
"""
import ctypes, json, os, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import numpy as np
import win32gui, win32con
from PIL import ImageGrab
from pywinauto import Desktop
import win32com.client as wc
from warplab import Lab
import probe_svgfill as P
from _f5_common import getm, graph_xy
from _f5_drag import drag, click, find_bars

u = ctypes.windll.user32
SW, SH = u.GetSystemMetrics(0), u.GetSystemMetrics(1)
Y = [2.0, 5.0, 3.0, 4.0, 5.0, 2.0, 1.0]
BOX = (60, 30, 560, 380)
lab = Lab(visible=True); out = dict(screen=(SW, SH), y=Y)


def shot(tag, box=None):
    img = ImageGrab.grab(box, all_screens=True); img.save(os.path.join(P.OUT, f"f5_lock_{tag}.png")); return img


def hwnd_of_pres():
    t = lab.p.Name.split(".")[0]
    return [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle


HWND = None


def focus():
    """Bring the probe's PowerPoint window forward (pywinauto set_focus, as the older probes do) and verify."""
    fg = lambda: win32gui.GetAncestor(win32gui.GetForegroundWindow(), 2)
    if fg() != HWND:
        Desktop(backend="uia").window(handle=HWND).set_focus(); time.sleep(0.8)
    if fg() != HWND:
        raise RuntimeError(f"PowerPoint not in front: foreground is {win32gui.GetWindowText(fg())!r}")


def guard(x, y):
    """Abort unless PowerPoint is in front and the point (x, y) lies over the probe's PowerPoint window."""
    focus()
    root = win32gui.GetAncestor(win32gui.WindowFromPoint((int(x), int(y))), 2)
    if root != HWND:
        raise RuntimeError(f"point {(x, y)} is over {win32gui.GetWindowText(root)!r}, not the probe window")


def gclick(x, y): guard(x, y); click(x, y)


def gdrag(x0, y0, x1, y1, **k): guard(x0, y0); drag(x0, y0, x1, y1, **k)


def esc():
    focus()
    u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.6)


def bars_now(sh, win):
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    box = (max(0, px(sh.Left) - 200), max(0, py(sh.Top) - 200), min(SW, px(sh.Left + sh.Width) + 200), SH)
    img = ImageGrab.grab(box, all_screens=True)
    b = [x for x in find_bars(img, box[:2]) if x[2] - x[1] > 15]
    return b, img


try:
    win = lab.p.Windows(1); win.Activate()
    hwnd = hwnd_of_pres(); HWND = hwnd
    win32gui.ShowWindow(hwnd, win32con.SW_RESTORE); time.sleep(0.5)
    win32gui.MoveWindow(hwnd, 0, 0, SW, SH - 40, True); time.sleep(0.8)
    win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.6)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    out["snap"] = dict(grid=cb.GetPressedMso("SnapToGrid"), shapes=cb.GetPressedMso("SnapToShapes"))
    sh, ch, ds = graph_xy(lab, Y, box=BOX, chart_type=51)
    sh.Name = "GRAPH"
    # scroll the slide so the chart is at the top of the view
    win.ScrollIntoView(sh.Left, sh.Top, 10, 10); time.sleep(0.5)

    # 1. measure the in-place rendering, then push the window down so the edge cuts the columns at ~level 2.5
    focus(); sh.OLEFormat.DoVerb(1); time.sleep(3); focus()
    bars, img = bars_now(sh, win); img.save(os.path.join(P.OUT, "f5_lock_0inplace.png"))
    out["bars_before_move"] = bars
    if len(bars) < 7: raise RuntimeError(f"bars {bars}")
    base = int(np.median([b[2] for b in bars]))
    top5 = bars[1][1]                                     # column 2 has value 5
    row_25 = base - (base - top5) * 2.5 / 5.0
    dy = int(round((SH - 1) - row_25))
    out["move"] = dict(base=base, top5=top5, row_level_2_5=row_25, dy=dy)
    esc(); esc()
    r = win32gui.GetWindowRect(hwnd)
    win32gui.MoveWindow(hwnd, r[0], r[1] + dy, r[2] - r[0], r[3] - r[1], True); time.sleep(1.0)
    out["window_rect_after_move"] = win32gui.GetWindowRect(hwnd)
    win.Activate(); time.sleep(0.5); focus()
    sh.OLEFormat.DoVerb(1); time.sleep(3); focus()
    bars, img = bars_now(sh, win); img.save(os.path.join(P.OUT, "f5_lock_1moved.png"))
    out["bars_after_move"] = bars
    if len(bars) < 7: raise RuntimeError(f"bars after move {bars}")

    # 2. Test A: clamp-drag columns 2, 4, 5 (values 5, 4, 5) into the bottom edge
    res = []
    for k in (1, 3, 4, 1):
        bars, _ = bars_now(sh, win)
        bx, top, bot = bars[k]
        mid = (top + min(bot, SH - 1)) // 2
        gclick(bx, mid); time.sleep(1.5); gclick(bx, mid); time.sleep(1.5); gclick(bx, top + 2); time.sleep(1.5)
        gdrag(bx, top, bx, SH + 300, steps=60)            # SetCursorPos clamps to the last row, like the hand
        cur = win32gui.GetCursorPos()
        vals = [ds.Cells(i, 2).Value for i in range(2, 9)]
        res.append(dict(column=k + 1, press=(bx, top), cursor_at_release=cur, values=vals))
        print(res[-1], flush=True)
    out["testA"] = res
    bars, img = bars_now(sh, win); img.save(os.path.join(P.OUT, "f5_lock_2after.png"))
    out["bars_after_drags"] = bars

    # 3. Test B: a PowerPoint rectangle's bottom handle dragged into the same edge
    esc(); esc(); win.Activate(); time.sleep(0.8)
    rect = lab.s.Shapes.AddShape(1, BOX[0] + BOX[2] + 40, BOX[1] + 40, 80, 120); rect.Name = "EDGE"
    focus(); rect.Select(); time.sleep(0.6)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    hx, hy = px(rect.Left + rect.Width / 2), py(rect.Top + rect.Height)
    gdrag(hx, hy, hx, SH + 300, steps=60)
    out["edge_rect"] = dict(top=rect.Top, height=rect.Height, bottom=rect.Top + rect.Height,
                            cursor=win32gui.GetCursorPos(), px_per_pt=(py(500) - py(100)) / 400.0)
    print("edge rect", out["edge_rect"], flush=True)
    # bake the chart and get the level of the edge in data units
    pic = None
    for _ in range(6):
        try: sh.Copy(); time.sleep(0.6); pic = lab.s.Shapes.PasteSpecial(2)(1); break
        except Exception: time.sleep(0.8)
    pic.Left, pic.Top = sh.Left, sh.Top
    parts = []
    def flat(sr):
        for i in range(1, sr.Count + 1):
            s = sr.Item(i)
            if s.Type == 6:
                try: flat(s.Ungroup())
                except Exception: parts.append(s)
            else: parts.append(s)
    flat(pic.Ungroup())
    info = []
    for p in parts:
        try: fv, rgb = p.Fill.Visible, p.Fill.ForeColor.RGB
        except Exception: fv, rgb = 0, None
        info.append(dict(T=p.Top, H=p.Height, L=p.Left, W=p.Width, fill=bool(fv), rgb=rgb, type=p.Type))
    from collections import Counter
    cnt = Counter(d["rgb"] for d in info if d["fill"] and d["H"] > 20 and d["W"] > 10)
    col_rgb = next((c for c, n in cnt.items() if n == 7), None)
    cols = sorted([d for d in info if d["fill"] and d["rgb"] == col_rgb and d["H"] > 20], key=lambda d: d["L"])
    final = [ds.Cells(i, 2).Value for i in range(2, 9)]
    out["final_values"] = final
    base_pt = np.median([d["T"] + d["H"] for d in cols])
    hs = np.array([d["H"] for d in cols]); vs = np.array(final)
    scale = float(np.polyfit(vs, hs, 1)[0])               # pt per data unit
    out["bake"] = dict(base_pt=float(base_pt), pt_per_unit=scale,
                       col_tops=[d["T"] for d in cols], col_heights=[d["H"] for d in cols])
    out["edge_level_from_bake"] = float((base_pt - out["edge_rect"]["bottom"]) / scale)
    print("edge level from bake", out["edge_level_from_bake"], "final", final, flush=True)
finally:
    json.dump(out, open("f5_screenlock.json", "w"), indent=1, default=str)
    try:
        h = hwnd_of_pres(); win32gui.ShowWindow(h, win32con.SW_MAXIMIZE)
    except Exception: pass
    try: lab.close()
    except Exception as e: print("close", e)
