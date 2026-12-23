"""Probe P1 (PLAN-probes-screenlock): is the outline band of warped text still constant width?
Outline-only glyph "O" (6 pt red line, no fill), several Transform presets; slide rendered at 4 px/pt;
band thickness = 2 * distance-transform on the skeleton. Constant 24 px => PowerPoint warps the glyph
then strokes it with a fixed pen; varying => the stroke is warped with the glyph.
COM only creates objects and renders. Own presentation (windowed, as Lab does)."""
import os, sys, json, tempfile
import numpy as np
from scipy import ndimage
from PIL import Image
from warplab import Lab
PRESETS = {"plain": 0, "triangle": 2, "triangleInv": 3, "inflate": 20, "deflateInflate": 26}
W = float(sys.argv[1]) if len(sys.argv) > 1 else 6.0
lab = Lab(visible=True)
res = {}
try:
    for name, k in PRESETS.items():
        for sh in list(lab.s.Shapes): sh.Delete()
        tb = lab.s.Shapes.AddTextbox(1, 280, 70, 400, 400)
        tf = tb.TextFrame2; tf.AutoSize = 0; tf.WordWrap = 0
        tf.TextRange.Text = "O"
        f = tf.TextRange.Font; f.Name = "Arial"; f.Size = 300
        f.Fill.Visible = 0
        f.Line.Visible = -1; f.Line.Weight = W; f.Line.ForeColor.RGB = 0x0000FF   # BGR red
        tb.Left, tb.Top, tb.Width, tb.Height = 280, 70, 400, 400
        tf.WarpFormat = k
        path = os.path.join(tempfile.gettempdir(), f"p1_{name}.png")
        lab.s.Export(path, "PNG", 3840, 2160)
        im = np.array(Image.open(path).convert("RGB")).astype(int)
        m = (im[:, :, 0] > 200) & (im[:, :, 1] < 80) & (im[:, :, 2] < 80)
        edt = ndimage.distance_transform_edt(m)
        sk = m & (edt >= ndimage.maximum_filter(edt, 5)) & (edt > 3)
        th = 2 * edt[sk]
        q = np.percentile(th, [5, 25, 50, 75, 95]) / 4.0     # back to points
        res[name] = dict(px_on=int(m.sum()), skel=int(sk.sum()), thickness_pt_pctl_5_25_50_75_95=[round(x, 3) for x in q],
                         min=round(th.min() / 4, 3), max=round(th.max() / 4, 3))
        print(name, res[name])
finally:
    json.dump(res, open("p1_stroke_warp.json", "w"), indent=1)
    lab.close()
