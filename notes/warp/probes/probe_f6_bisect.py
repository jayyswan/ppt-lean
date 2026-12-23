"""Batch 2, F6 helper: find which chart-internal-shape call crashes PowerPoint. Prints each step."""
import sys, time
from warplab import Lab
step = sys.argv[1] if len(sys.argv) > 1 else "all"
lab = Lab(visible=True)
def say(*a): print(*a, flush=True)
try:
    sh = lab.s.Shapes.AddChart2(-1, 74, 60, 40, 700, 460); ch = sh.Chart; say("chart ok")
    try: ch.ChartData.Activate(); time.sleep(1); ch.ChartData.Workbook.Close(); say("data closed")
    except Exception as e: say("data err", e)
    say("chart.Shapes count", ch.Shapes.Count)
    if step in ("addshape", "all"):
        el = ch.Shapes.AddShape(9, 300, 200, 120, 80); say("addshape ok", el.Left, el.Top, el.Width, el.Height)
    if step in ("freeform", "all") or step.startswith("ff"):
        fb = ch.Shapes.BuildFreeform(0, 100, 300); say("buildfreeform ok")
        fb.AddNodes(1, 1, 200, 100, 350, 400, 500, 150); say("addnodes ok")
        cs = fb.ConvertToShape(); say("convert ok", cs.Left, cs.Top)
    if step in ("addcurve", "all"):
        import array
        pts = [[100.0, 300.0], [200.0, 100.0], [350.0, 400.0], [500.0, 150.0]]
        cs = ch.Shapes.AddCurve(pts); say("addcurve ok", cs.Left, cs.Top)
    import os, probe_svgfill as P
    if step.endswith("png") or step == "all":
        sh.Export(os.path.join(P.OUT, "f6_inner_linear.png"), 2); say("png linear ok")
    if step.endswith("emf"):
        pic, e = P.emf_paste(lab, sh, "f6_inner_linear"); say("emf ok", e.get("dissect", {}).get("path_sizes")); pic.Delete()
    if step.startswith("err"):
        s1 = ch.SeriesCollection(1); s1.ErrorBar(1, 1, 1, 0.5); say("errY ok"); s1.ErrorBar(-4168, 1, 1, 0.5); say("errX ok")
    ch.Axes(1).ScaleType = -4133; say("log ok", ch.Shapes.Count)
    if step.endswith("png") or step == "all":
        sh.Export(os.path.join(P.OUT, "f6_inner_log.png"), 2); say("png log ok")
    if step.endswith("emf"):
        pic, e = P.emf_paste(lab, sh, "f6_inner_log"); say("emf log ok", e.get("dissect", {}).get("path_sizes")); pic.Delete()
    for i in range(1, ch.Shapes.Count + 1):
        s = ch.Shapes(i); say("inner", s.Name, s.Left, s.Top, s.Width, s.Height)
finally:
    try: lab.close()
    except Exception as e: say("close err", e)
