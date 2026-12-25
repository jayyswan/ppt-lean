"""Degree > 6 trendline probe, phase C: PowerPoint's modern (Excel-engine) chart. Observation by COM only.

Excel's documentation says only that a polynomial trendline's Order is "an integer greater than 1"; the OOXML
schema caps it at 6. Does the in-memory chart accept 7..9, and does it then draw / label a degree-7..9 fit?
Data: XY scatter, x = 1..10.

Usage: py probe_order7_modern.py -> order7_modern.json
"""
import json, re, time
import win32com.client as wc
from warplab import Lab
from _f5_common import getm

Y = [2, 5, 3, 3, 5, 2, 1, 4, 6, 2]; X = list(range(1, 11))
res = dict(x=X, y=Y)


def tstate(t):
    out = {}
    for k in ("Type", "Order", "Period"):
        try: out[k] = getattr(t, k)
        except Exception as e: out[k] = "ERR " + str(e)[:150]
    try:
        t.DisplayEquation = True; lbl = t.DataLabel; lbl.NumberFormat = "0.000000E+00"; txt = lbl.Text
        out["label"] = txt; pw = [int(p) if p else 1 for p in re.findall(r"x(\d*)", txt)]
        out["degree_from_label"] = max(pw) if pw else 0
    except Exception as e: out["label"] = "ERR " + str(e)[:150]
    return out


lab = Lab(visible=True)
try:
    sh = lab.s.Shapes.AddChart2(-1, -4169, 100, 80, 600, 400)
    ch = sh.Chart; cd = ch.ChartData; cd.Activate(); time.sleep(2)
    wb = cd.Workbook; ws = wc.Dispatch(getm(wb, 'Worksheets', 1))
    ws.Range("A1:D30").ClearContents()
    ws.Cells(1, 1).Value = "x"; ws.Cells(1, 2).Value = "y"
    for i, (x, y) in enumerate(zip(X, Y)): ws.Cells(i + 2, 1).Value = x; ws.Cells(i + 2, 2).Value = y
    ch.SetSourceData(f"='{ws.Name}'!$A$1:$B${len(X) + 1}")
    try: wb.Application.WindowState = -4140
    except Exception: pass
    time.sleep(1)
    ser = ch.SeriesCollection(1)
    t = ser.Trendlines().Add(3, 6); res["poly6"] = tstate(t)
    for k in (7, 8, 9):
        try: t.Order = k; res[f"set{k}"] = dict(set="ok", **tstate(t))
        except Exception as e: res[f"set{k}"] = dict(set="ERR " + str(e)[:200], **tstate(t))
        print(k, res[f"set{k}"])
    try: t2 = ser.Trendlines().Add(3, 9); res["add9"] = tstate(t2)
    except Exception as e: res["add9"] = "ERR " + str(e)[:200]
    print("add9", res["add9"])
    try: wb.Close(False)
    except Exception: pass
finally:
    lab.close()
json.dump(res, open("order7_modern.json", "w"), indent=1)
