"""Batch 2, F5 helpers: a Microsoft Graph (MSGraph.Chart.8) XY chart with 7 points, set up by COM."""
import time
import win32com.client as wc

def getm(obj, name, *a):
    oo = obj._oleobj_; return oo.Invoke(oo.GetIDsOfNames(name), 0, 3, 1, *a)

def graph_xy(lab, Y, X=None, box=(150, 100, 560, 380), chart_type=-4169):
    sh = lab.s.Shapes.AddOLEObject(*box, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; app = ch.Application; ds = app.DataSheet
    ds.Cells.ClearContents()
    X = X or list(range(1, len(Y) + 1))
    ds.Cells(1, 2).Value = "y"
    for i, (x, y) in enumerate(zip(X, Y)):
        ds.Cells(i + 2, 1).Value = x; ds.Cells(i + 2, 2).Value = y
    app.PlotBy = 2                       # xlColumns
    ch.ChartType = chart_type
    return sh, ch, ds
