import time, ctypes
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from warplab import Lab
lab = Lab(visible=True)
try:
    lab.p.Windows(1).Activate(); lab.p.Windows(1).WindowState = 3; time.sleep(1)
    sh = lab.s.Shapes.AddOLEObject(100, 100, 400, 300, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object
    print("ChartType", ch.ChartType, "nSeries", ch.SeriesCollection().Count)
    s = ch.SeriesCollection().Item(1)
    print("name", s.Name, "values", s.Values, "x", s.XValues)
    for t in ("ChartType",):
        pass
    try:
        ch.ChartType = 74  # xlXYScatterLines? try
        print("ChartType now", ch.ChartType)
    except Exception as e: print("ct fail", repr(e)[:120])
    try:
        tl = s.Trendlines().Add(3, 6)   # xlPolynomial=3
        print("trendline ok, order", tl.Order, "type", tl.Type)
    except Exception as e: print("trend fail", repr(e)[:200])
    try:
        print("Points", s.Points().Count, "pt1 left/top", s.Points().Item(1).Left, s.Points().Item(1).Top)
    except Exception as e: print("pts fail", repr(e)[:150])
finally:
    lab.close()
