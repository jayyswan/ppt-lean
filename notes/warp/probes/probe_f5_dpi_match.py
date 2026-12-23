"""Batch 2, F5: does Graph's in-place view sit exactly where its slide picture does? (no clicks)

For screen-snap targeting, a level built in slide geometry must be the same level in the Graph view the
drag acts on. At 125 % display scaling the in-place view is drawn about 1.28x the slide picture. This
probe measures, at the current scaling and at 100 %, the columns of a fixed-axis Graph column chart in
(a) the slide picture and (b) the in-place view, and reports the offsets. It switches the display to
100 % with SPI_SETLOGICALDPIOVERRIDE and restores the original setting in `finally`.

Usage: py probe_f5_dpi_match.py -> f5_dpi_match.json, screenshots %TEMP%\\svgfill\\f5_dpi_*.png
"""
import ctypes, json, os, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import numpy as np
from scipy import ndimage
import win32gui, win32con
from PIL import ImageGrab
from pywinauto import Desktop
from warplab import Lab
import probe_svgfill as P
from _f5_common import getm

u = ctypes.windll.user32
Y = [5, 5, 3, 5, 5, 2, 1]
COL = np.array([21, 96, 130])
LOCK = False
SCALES = [100, 125, 150, 175, 200, 225, 250, 300, 350, 400, 450, 500]


def put(obj, name, val):
    oo = getattr(obj, "_oleobj_", obj); oo.Invoke(oo.GetIDsOfNames(name), 0, 4, 0, val)


def get_rel():
    v = ctypes.c_int(0); u.SystemParametersInfoW(0x009E, 0, ctypes.byref(v), 0); return v.value


def set_rel(r):
    u.SystemParametersInfoW(0x009F, r, None, 1)


def monitor_scale():
    mon = u.MonitorFromPoint(ctypes.c_longlong(0), 1)
    x, y = ctypes.c_uint(), ctypes.c_uint()
    ctypes.windll.shcore.GetDpiForMonitor(mon, 0, ctypes.byref(x), ctypes.byref(y))
    return round(x.value / 96 * 100)


def bars(img, x0, y0):
    a = np.asarray(img.convert("RGB")).astype(int)
    lab_, n = ndimage.label(np.abs(a - COL).max(2) <= 10)
    out = []
    for i, sl in enumerate(ndimage.find_objects(lab_)):
        h, w = sl[0].stop - sl[0].start, sl[1].stop - sl[1].start
        if w >= 15 and h >= 10:
            out.append(dict(left=x0 + sl[1].start, right=x0 + sl[1].stop - 1, top=y0 + sl[0].start, bottom=y0 + sl[0].stop - 1, w=w, h=h))
    if out:
        wm = np.median([b["w"] for b in out]); out = [b for b in out if abs(b["w"] - wm) <= 4]
    return sorted(out, key=lambda b: b["left"])


def marker(img, x0, y0):
    a = np.asarray(img.convert("RGB")).astype(int)
    m = (a[..., 0] > 230) & (a[..., 1] < 30) & (a[..., 2] < 30)
    ys, xs = np.nonzero(m)
    return dict(top=int(y0 + ys.min()), bottom=int(y0 + ys.max()), left=int(x0 + xs.min())) if len(ys) else None


def measure(tag):
    lab = Lab(visible=True); res = dict(scale=monitor_scale())
    try:
        win = lab.p.Windows(1); win.Activate()
        t = lab.p.Name.split(".")[0]
        hw = [w for w in Desktop(backend="uia").windows() if t in w.window_text()][0].handle
        win32gui.ShowWindow(hw, win32con.SW_MAXIMIZE); time.sleep(0.8)
        Desktop(backend="uia").window(handle=hw).set_focus(); time.sleep(0.8)
        win.ViewType = 9; win.View.Zoom = 100; time.sleep(0.6)
        sh = lab.s.Shapes.AddOLEObject(Left=60, Top=40, ClassName="MSGraph.Chart.8")
        sh.Width = 420; sh.Height = 300
        ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
        ds.Cells.ClearContents(); ds.Cells(1, 2).Value = "y"
        for i, y in enumerate(Y): ds.Cells(i + 2, 1).Value = i + 1; ds.Cells(i + 2, 2).Value = y
        app.PlotBy = 2; ch.ChartType = 51
        ax = getm(ch, "Axes", 2); put(ax, "MinimumScale", 0.0); put(ax, "MaximumScale", 6.0)
        put(ch, "HasLegend", False)
        if LOCK:
            for a in (1, 2):
                try: put(getm(ch, "Axes", a), "TickLabelPosition", -4142)
                except Exception as e: res.setdefault("errs", []).append(f"ticklabels {a}: {e}")
            pa = getm(ch, "PlotArea")
            for k, v in (("Left", 20.0), ("Top", 20.0), ("Width", 360.0), ("Height", 240.0)):
                try: put(pa, k, v)
                except Exception as e: res.setdefault("errs", []).append(f"plotarea {k}: {e}")
        mk = lab.s.Shapes.AddShape(1, sh.Left + sh.Width + 20, sh.Top + 50, 30, 100)
        mk.Fill.ForeColor.RGB = 0x0000FF; mk.Line.Visible = 0
        # refresh the slide picture at this size: activate, then leave
        sh.OLEFormat.DoVerb(1); time.sleep(3)
        u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.5)
        u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(1.0)
        win.ScrollIntoView(sh.Left, sh.Top, sh.Width, sh.Height); time.sleep(0.8)
        px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
        frame = (px(sh.Left), py(sh.Top), px(sh.Left + sh.Width), py(sh.Top + sh.Height))
        res["frame_px"] = frame; res["px_per_pt"] = (px(400) - px(100)) / 300
        box = (frame[0] - 60, frame[1] - 60, frame[2] + 200, frame[3] + 120)
        img = ImageGrab.grab(box); img.save(os.path.join(P.OUT, f"f5_dpi_{tag}_slide.png"))
        res["slide"] = bars(img, box[0], box[1]); res["marker_slide"] = marker(img, box[0], box[1])
        if win32gui.GetAncestor(win32gui.GetForegroundWindow(), 2) != hw:
            Desktop(backend="uia").window(handle=hw).set_focus(); time.sleep(0.8)
        sh.OLEFormat.DoVerb(1); time.sleep(3)
        img = ImageGrab.grab(box); img.save(os.path.join(P.OUT, f"f5_dpi_{tag}_inplace.png"))
        res["inplace"] = bars(img, box[0], box[1]); res["marker_inplace"] = marker(img, box[0], box[1])
        res["values_after"] = [ds.Cells(i, 2).Value for i in range(2, 9)]
        u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.5)
    finally:
        try: lab.close()
        except Exception as e: res["close"] = str(e)
    s, ip = res.get("slide", []), res.get("inplace", [])
    if len(s) == 7 and len(ip) == 7:
        def fit(bs):
            k, c = np.polyfit(np.array(Y, float), [b["top"] for b in bs], 1); return -k, c
        res["slide_px_per_unit"], res["slide_row0"] = fit(s)
        res["inplace_px_per_unit"], res["inplace_row0"] = fit(ip)
        ms, mi = res.get("marker_slide"), res.get("marker_inplace")
        res["view_shift"] = (mi["top"] - ms["top"], mi["left"] - ms["left"]) if ms and mi else None
        res["d_top"] = [b["top"] - a["top"] for a, b in zip(s, ip)]
        res["d_bottom"] = [b["bottom"] - a["bottom"] for a, b in zip(s, ip)]
        res["d_left"] = [b["left"] - a["left"] for a, b in zip(s, ip)]
        res["d_width"] = [b["w"] - a["w"] for a, b in zip(s, ip)]
    return res


out = {"scale": monitor_scale()}
LOCK = False; out["free_layout"] = measure("free")
LOCK = True; out["locked_layout"] = measure("locked")
json.dump(out, open("f5_dpi_match.json", "w"), indent=1, default=str)
for k in ("free_layout", "locked_layout"):
    r = out[k]
    print(k, "scale", r.get("scale"), "errs", r.get("errs"), "view shift", r.get("view_shift"))
    print("   ppu slide/inplace", r.get("slide_px_per_unit"), r.get("inplace_px_per_unit"), "row0", r.get("slide_row0"), r.get("inplace_row0"))
    for f in ("d_top", "d_bottom", "d_left", "d_width"): print("  ", f, r.get(f))
    if "d_top" not in r: print("   bars", len(r.get("slide", [])), len(r.get("inplace", [])))
