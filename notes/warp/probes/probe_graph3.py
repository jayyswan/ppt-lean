"""Probe P5b: Microsoft Graph object model: data sheet, XY type, polynomial trendline order 6, points.
COM only observes/sets for measurement. Own presentation."""
import time, ctypes, sys
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import win32com.client as wc
from warplab import Lab
lab = Lab(visible=True)
def getm(obj, name, *args):
    oo = obj._oleobj_; did = oo.GetIDsOfNames(name)
    return oo.Invoke(did, 0, 3, 1, *args)
try:
    lab.p.Windows(1).Activate(); time.sleep(1)
    sh = lab.s.Shapes.AddOLEObject(100, 100, 400, 300, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object
    app = ch.Application
    print("app", app.Name if hasattr(app, "Name") else app)
    try:
        ds = app.DataSheet
        print("datasheet dir", [d for d in dir(ds) if not d.startswith("_")][:30])
        rg = ds.Range("A1:D5")
        print("A1:D5", rg.Value)
    except Exception as e: print("datasheet fail", repr(e)[:200])
    try:
        ch.ChartType = -4169    # xlXYScatter
        print("ChartType", ch.ChartType)
    except Exception as e: print("type fail", repr(e)[:200])
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    try:
        tl = wc.Dispatch(getm(s, "Trendlines")); 
        tl2 = tl.Add(3, 6)
        print("trendline added", tl2.Type, tl2.Order)
    except Exception as e: print("trend fail", repr(e)[:300])
    try:
        pts = wc.Dispatch(getm(s, "Points"))
        print("points", pts.Count)
    except Exception as e: print("pts fail", repr(e)[:150])
finally:
    lab.close()
