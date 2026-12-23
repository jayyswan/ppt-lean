"""Probe P5c: drag a Microsoft Graph data marker with the mouse; read the data sheet before/after.
Setup via COM (7 XY points), the drag is a real mouse drag. Takes the screen and mouse.
Usage: py probe_graph_drag.py"""
import time, ctypes, json
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import win32com.client as wc
from pywinauto import mouse
from warplab import Lab
lab = Lab(visible=True)
def getm(obj, name, *a):
    oo = obj._oleobj_; return oo.Invoke(oo.GetIDsOfNames(name), 0, 3, 1, *a)
out = {}
try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3; time.sleep(1)
    sh = lab.s.Shapes.AddOLEObject(150, 100, 500, 350, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; ds = ch.Application.DataSheet
    for r in range(1, 20):
        for c in range(1, 8):
            try: ds.Cells(r, c).Value = ""
            except Exception: pass
    ds.Cells(1, 1).Value = "x"; ds.Cells(1, 2).Value = "y"
    for i in range(7):
        ds.Cells(i + 2, 1).Value = i + 1; ds.Cells(i + 2, 2).Value = (i + 1) ** 2 % 7 + 1
    ch.ChartType = -4169
    try: ch.SetSourceData(ds.Range("A1:B8"), 2)
    except Exception as e: out["setsource"] = repr(e)[:120]
    print("src", out)
    def vals(): return [[ds.Cells(r, c).Value for c in (1, 2)] for r in range(2, 9)]
    out["before"] = vals(); print("before", out["before"])
    sh.OLEFormat.DoVerb(1); time.sleep(3)      # in-place activate
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    pts = wc.Dispatch(getm(s, "Points"))
    p4 = wc.Dispatch(getm(pts, "Item", 4)) if False else None
    try:
        pt = getm(pts, "Item", 4); pt = wc.Dispatch(pt)
        out["pt4"] = (pt.Left, pt.Top)
    except Exception as e: out["pt4"] = repr(e)[:160]
    print("pt4", out["pt4"])
    ca = ch.ChartArea; out["chartarea"] = (ca.Left, ca.Top, ca.Width, ca.Height); print(out["chartarea"])
    out["shape"] = (sh.Left, sh.Top, sh.Width, sh.Height)
    # screen pixel of the shape's top-left
    w = lab.p.Windows(1)
    px = w.PointsToScreenPixelsX(sh.Left); py_ = w.PointsToScreenPixelsY(sh.Top)
    out["shape_px"] = (px, py_)
    json.dump(out, open("graph_drag.json", "w"), default=str, indent=1)
finally:
    time.sleep(1)
    lab.close()
