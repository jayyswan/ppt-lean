"""Batch 2, F6: does a log axis act on a drawn curve that is not a trendline?

XY scatter chart, x = 1..8 (fill-handle values). Before and after switching the X axis to log scale:
 1. a freeform Bezier curve and an ellipse added inside the chart (Chart.Shapes, the COM twin of
    "select the chart, Insert > Shapes"): COM geometry and EMF path points;
 2. series drawn with straight lines (control) and with smoothed lines: EMF path of the series;
 3. X and Y error bars: are their segments still straight?
EMF via Copy > Paste Special EMF. Usage: py probe_f6_logmap.py [--inner] -> f6_logmap.json
--inner adds the chart-internal shapes (route 1); its first run crashed PowerPoint in chart.dll.
"""
import json, os, time
import numpy as np
from warplab import Lab
import probe_svgfill as P
from emfparse import dissect

import sys
INNER = "--inner" in sys.argv
lab = Lab(visible=True); out = {}


def chart(xltype):
    sh = lab.s.Shapes.AddChart2(-1, xltype, 60, 40, 700, 460); ch = sh.Chart
    ch.ChartData.Activate(); time.sleep(1.0)
    ws = ch.ChartData.Workbook.Worksheets(1)
    ws.Range("A1:D20").ClearContents()
    ws.Range("A1").Value = "x"; ws.Range("B1").Value = "y"
    for i in range(8):
        ws.Cells(i + 2, 1).Value = i + 1; ws.Cells(i + 2, 2).Value = (i + 1) % 3 + 1
    ch.SetSourceData("='Sheet1'!$A$1:$B$9")
    ch.ChartData.Workbook.Close(); time.sleep(0.5)
    return sh, ch


def emf_paths(sh, tag):
    pic, e = P.emf_paste(lab, sh, tag)
    d = dissect(open(os.path.join(P.OUT, tag + ".emf"), "rb").read())
    pic.Delete()
    return d["paths"], e.get("dissect", {}).get("emfp", {})


def seg_kinds(path):
    return "".join({0: "M", 1: "L", 3: "C"}.get(t & 7, "?") for _, _, t in path)


def geom(s):
    return dict(left=round(s.Left, 3), top=round(s.Top, 3), w=round(s.Width, 3), h=round(s.Height, 3))


try:
    res = {}
    for name, xl in (("lines", 74), ("smooth", 72)):
        sh, ch = chart(xl)
        r = {}
        try:
            # 1. shapes inside the chart
            inner = {}
            if not INNER:
                inner["skipped"] = "chart-internal shapes skipped (crashed chart.dll on 2026-12-22)"
            else:
              try:
                fb = ch.Shapes.BuildFreeform(0, 100, 300)
                fb.AddNodes(1, 1, 200, 100, 350, 400, 500, 150); cs = fb.ConvertToShape(); cs.Name = "INCURVE"
                el = ch.Shapes.AddShape(9, 300, 200, 120, 80); el.Name = "INELL"
                inner["ok"] = True
              except Exception as ex:
                inner["error"] = repr(ex)[:200]
            # 3. error bars
            try:
                s1 = ch.SeriesCollection(1)
                s1.ErrorBar(1, 1, 1, 0.5)     # xlY, xlBoth, xlFixedValue
                s1.ErrorBar(-4168, 1, 1, 0.5)  # xlX
                r["errorbars"] = True
            except Exception as ex:
                r["errorbars"] = repr(ex)[:120]
            for scale in ("linear", "log"):
                if scale == "log":
                    ch.Axes(1).ScaleType = -4133     # xlScaleLogarithmic on the X (value) axis
                    time.sleep(0.5)
                    r["x_scale_read"] = ch.Axes(1).ScaleType
                if inner.get("ok"):
                    inner[scale] = dict(curve=geom(ch.Shapes("INCURVE")), ellipse=geom(ch.Shapes("INELL")))
                paths, emfp = emf_paths(sh, f"f6_{name}_{scale}")
                r[scale] = dict(n_paths=len(paths), kinds=[seg_kinds(p) for p in paths],
                                paths=[[(round(x, 2), round(y, 2), t) for x, y, t in p] for p in paths])
                print(name, scale, [seg_kinds(p) for p in paths])
            r["inner_shapes"] = inner
        finally:
            sh.Delete()
        res[name] = r
    out = res
finally:
    json.dump(out, open("f6_logmap.json", "w"), indent=1, default=str)
    lab.close()
