"""Degree > 6 trendline probe, phase A: does Microsoft Graph's engine ever hold a polynomial order above 6?

Observation by COM only (not a construction): if no path through the object model gets an order of 7+ into
a polynomial trendline, a UI path that the dialog forgot to check is unlikely to either. Paths tried:
  A1  Trendlines.Add(xlPolynomial, Order=7..9)
  A2  set Order = 7..9 on an order-6 polynomial trendline
  A3  moving average with Period = 9, then Type := xlPolynomial (the binary chart record keeps the
      polynomial order and the moving-average period in one byte)
  A4  as A3, but the type change goes the other way first (poly 6 -> movavg 9 -> poly)
For each: the read-back Type / Order / Period, and the equation label (its number of terms is the degree).
Data: x = 1..10, y = small integers, so a degree-9 fit is determined and differs from any degree-6 fit.

Usage: py probe_graph_order7_engine.py -> graph_order7_engine.json
"""
import json, re, time, traceback
import win32com.client as wc
from warplab import Lab
from _f5_common import getm, graph_xy

Y = [2, 5, 3, 3, 5, 2, 1, 4, 6, 2]
X = list(range(1, 11))
POLY, MOVAVG = 3, 6


def put(o, name, v): o._oleobj_.Invoke(o._oleobj_.GetIDsOfNames(name), 0, 4, 0, v)


def state(t):
    out = {}
    for k in ("Type", "Order", "Period"):
        try: out[k] = getm(t, k)
        except Exception as e: out[k] = "ERR " + str(e)[:120]
    try:
        put(t, "DisplayEquation", True)
        lbl = wc.Dispatch(getm(t, "DataLabel")); put(lbl, "NumberFormat", "0.000000E+00")
        txt = getm(lbl, "Text"); out["label"] = txt
        pw = [int(p) if p else 1 for p in re.findall(r"x(\d*)", txt)]
        out["degree_from_label"] = max(pw) if pw else 0
    except Exception as e: out["label"] = "ERR " + str(e)[:120]
    return out


def attempt(name, fn, res):
    try: res[name] = fn()
    except Exception as e: res[name] = dict(error=str(e)[:300], tb=traceback.format_exc()[-400:])
    print(name, json.dumps(res[name])[:400])


lab = Lab(visible=True); res = dict(x=X, y=Y)
try:
    sh, ch, ds = graph_xy(lab, Y, X)
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    tc = lambda: wc.Dispatch(getm(s, "Trendlines"))

    def clear():
        n = getm(tc(), "Count")
        for i in range(n, 0, -1): getm(wc.Dispatch(getm(tc(), "Item", i)), "Delete")

    def a1():
        out = {}
        for k in (7, 9):
            clear()
            try: t = wc.Dispatch(getm(tc(), "Add", POLY, k)); out[k] = state(t)
            except Exception as e: out[k] = "ERR " + str(e)[:200]
        return out

    def a2():
        out = {}
        for k in (7, 9):
            clear(); t = wc.Dispatch(getm(tc(), "Add", POLY, 6))
            try: put(t, "Order", k); out[k] = dict(set="ok", **state(t))
            except Exception as e: out[k] = dict(set="ERR " + str(e)[:200], **state(t))
        return out

    def a3():
        clear(); t = wc.Dispatch(getm(tc(), "Add", MOVAVG))
        steps = {}
        try: put(t, "Period", 9); steps["period9"] = state(t)
        except Exception as e: steps["period9"] = "ERR " + str(e)[:200]
        try: put(t, "Type", POLY); steps["to_poly"] = state(t)
        except Exception as e: steps["to_poly"] = "ERR " + str(e)[:200]
        return steps

    def a4():
        clear(); t = wc.Dispatch(getm(tc(), "Add", POLY, 6)); steps = dict(poly6=state(t))
        for nm, f in (("to_movavg", lambda: put(t, "Type", MOVAVG)), ("period9", lambda: put(t, "Period", 9)),
                      ("back_to_poly", lambda: put(t, "Type", POLY))):
            try: f(); steps[nm] = state(t)
            except Exception as e: steps[nm] = "ERR " + str(e)[:200]
        return steps

    for nm, fn in (("A1_add", a1), ("A2_set_order", a2), ("A3_movavg_to_poly", a3), ("A4_poly_movavg_poly", a4)):
        attempt(nm, fn, res)
    try:
        sh.OLEFormat.DoVerb(1); time.sleep(2); lab.p.Windows(1).Activate(); time.sleep(1)
        res["final_after_redraw"] = state(wc.Dispatch(getm(tc(), "Item", 1)))
    except Exception as e: res["final_after_redraw"] = "ERR " + str(e)[:200]
finally:
    lab.close()

json.dump(res, open("graph_order7_engine.json", "w"), indent=1)
print("saved graph_order7_engine.json")
