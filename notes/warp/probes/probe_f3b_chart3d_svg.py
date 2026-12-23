"""Batch 2, F3b: chart 3-D via SVG export (Shape.Export filter 6, as in batch 1 P3) and Paste Special
as SVG-graphic, with perspective on/off and right-angle axes on/off. Counts <path>/<image> in the SVG
and EMF+ bitmaps vs paths in the EMF. Usage: py probe_f3b_chart3d_svg.py -> f3b_chart3d_svg.json"""
import json, os, re, time
from warplab import Lab
import probe_svgfill as P
from emfparse import dissect, summary

CASES = [("3DColumn", -4100, False, 60), ("3DColumn", -4100, True, 0), ("3DLine", -4101, True, 0),
         ("3DPie", -4102, None, 0), ("2DColumn", 51, None, None), ("Surface", 83, False, 60)]
lab = Lab(visible=True); res = []
try:
    for name, xl, rightang, persp in CASES:
        rec = dict(chart=name, right_angle=rightang, persp=persp)
        try:
            sh = lab.s.Shapes.AddChart2(-1, xl, 80, 40, 640, 440); ch = sh.Chart
            try: ch.ChartData.Activate(); time.sleep(1); ch.ChartData.Workbook.Close()
            except Exception: pass
            if rightang is not None:
                ch.RightAngleAxes = rightang; ch.Rotation = 35; ch.Elevation = 25
                if not rightang: ch.Perspective = persp
            svg = os.path.join(P.OUT, f"f3b_{name}_{rightang}_{persp}.svg")
            sh.Export(svg, 6)
            t = open(svg, encoding="utf-8", errors="ignore").read()
            rec["svg"] = dict(bytes=len(t), paths=len(re.findall(r"<path", t)), images=len(re.findall(r"<image", t)),
                              polys=len(re.findall(r"<poly", t)))
            pic, e = P.emf_paste(lab, sh, f"f3b_{name}_{rightang}_{persp}")
            d = e.get("dissect", {})
            rec["emf"] = dict(bytes=e.get("emf_bytes"), path_sizes=d.get("path_sizes"),
                              drawimage=d.get("emfp", {}).get("DrawImagePoints", 0),
                              fillpath=d.get("emfp", {}).get("FillPath", 0), drawpath=d.get("emfp", {}).get("DrawPath", 0),
                              fillpoly=d.get("emfp", {}).get("FillPolygon", 0))
            pic.Delete(); sh.Delete()
        except Exception as ex:
            rec["error"] = repr(ex)[:300]
            for s in list(lab.s.Shapes): s.Delete()
        print(rec); res.append(rec)
finally:
    lab.close()
json.dump(res, open("f3b_chart3d_svg.json", "w"), indent=1)
