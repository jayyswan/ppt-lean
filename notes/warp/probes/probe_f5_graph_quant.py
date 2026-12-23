"""Batch 2, F5 check 2: quantization of the Graph column drag (current 365 Graph engine, in place).
For several axis maxima (value-axis MaximumScale set by COM, observation only) and several drag lengths
(px), select the 3rd column as a point, drag its top handle, read the stored value. Tells a pixel
lattice (step ~ axis span / plot height in px) from a decimal lattice (fixed number of decimals).
Usage: py probe_f5_graph_quant.py -> f5_graph_quant.json. Takes the screen and mouse."""
import json, time
import numpy as np
import win32com.client as wc
from PIL import ImageGrab
from warplab import Lab
from _f5_common import graph_xy, getm
from _f5_drag import drag, click, find_bars

def put(o, name, v): o._oleobj_.Invoke(o._oleobj_.GetIDsOfNames(name), 0, 4, 0, v)

lab = Lab(visible=True); out = []
try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3; time.sleep(1); win.View.ZoomToFit = True; time.sleep(0.5)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    for scale_max, Y in ((6, [2, 5, 3, 4, 5, 2, 1]), (0.06, [0.02, 0.05, 0.03, 0.04, 0.05, 0.02, 0.01]), (600, [200, 500, 300, 400, 500, 200, 100])):
        sh, ch, ds = graph_xy(lab, Y, box=(120, 60, 700, 440), chart_type=51)
        ax = wc.Dispatch(getm(ch, "Axes", 2))
        put(ax, "MinimumScale", 0); put(ax, "MaximumScale", scale_max)
        sh.OLEFormat.DoVerb(1); time.sleep(3)
        box = (px(sh.Left), py(sh.Top), px(sh.Left + sh.Width), py(sh.Top + sh.Height))
        rec = dict(scale_max=scale_max, drags=[])
        for dpx in (-50, -7, -13, -1, -23, 31, -3):
            img = ImageGrab.grab(box, all_screens=True)
            bars = find_bars(img, box[:2])
            bars = [b for b in bars if b[2] - b[1] > 20 and b[2] > box[1] + 0.6 * (box[3] - box[1])]
            if len(bars) < 3: rec["drags"].append(dict(dpx=dpx, error=f"bars {bars}")); continue
            bx, top, bot = bars[2]
            v0 = ds.Cells(4, 2).Value
            click(bx, (top + bot) // 2); time.sleep(1.5); click(bx, (top + bot) // 2); time.sleep(1.5)
            click(bx, top + 2); time.sleep(1.5)
            drag(bx, top, bx, top + dpx)
            v1 = ds.Cells(4, 2).Value
            rec["drags"].append(dict(dpx=dpx, before=v0, after=v1, bar_px=(bx, top, bot)))
            print(scale_max, dpx, v0, "->", v1, flush=True)
        rec["px_per_unit_est"] = None
        out.append(rec)
        win.Activate(); time.sleep(0.8)
        try:
            u = __import__("ctypes").windll.user32; u.keybd_event(0x1B, 0, 0, 0); u.keybd_event(0x1B, 0, 2, 0); time.sleep(0.5)
            lab.s.Shapes(1).Delete()
        except Exception as e: rec["cleanup"] = repr(e)[:100]
finally:
    json.dump(out, open("f5_graph_quant.json", "w"), indent=1, default=str)
    try: lab.close()
    except Exception as e: print("close", e)
