"""Batch 2, F5 checks 3-4 in the current Microsoft Graph engine (MSGraph.Chart.8, Office 365).

XY scatter, x = 1..7, an order-6 polynomial trendline. Check 3: is the trendline the exact
interpolant? (Equation label at 16 digits vs the exact Lagrange coefficients.) Check 4: the OLE
picture (Paste Special EMF) holds the trendline as a GDI MOVETO/LINETO polyline; map data to device
coordinates with the 7 marker polygons (affine per axis) and measure vertex distance to the exact
interpolant. Data are set by COM (observation of the engine, not a construction).

Usage: py probe_f5_graph_trend.py [y1,...,y7] -> f5_graph_trend.json
"""
import json, os, struct, sys, time
from fractions import Fraction as Fr
import numpy as np
import win32com.client as wc
from warplab import Lab
import probe_svgfill as P
from _f5_common import getm, graph_xy

Y = [float(v) for v in sys.argv[1].split(",")] if len(sys.argv) > 1 else [2, 5, 3, 3, 5, 2, 1]
X = list(range(1, 8))


def lagrange_coeffs(X, Y):
    """Exact coefficients (highest degree first) of the interpolant, as Fractions."""
    n = len(X); A = [[Fr(x) ** k for k in range(n - 1, -1, -1)] for x in X]; b = [Fr(y).limit_denominator(10**9) for y in Y]
    for i in range(n):                                    # Gauss-Jordan over Q
        p = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[p] = A[p], A[i]; b[i], b[p] = b[p], b[i]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i] / A[i][i]; A[r] = [a - f * c for a, c in zip(A[r], A[i])]; b[r] -= f * b[i]
    return [b[i] / A[i][i] for i in range(n)]


def gdi_records(data):
    """Classic EMF: MOVETOEX/LINETO points and POLYGON16 point lists, in order."""
    out, pos = [], 0
    while pos + 8 <= len(data):
        typ, size = struct.unpack_from("<II", data, pos)
        if size < 8: break
        if typ in (27, 54):
            out.append(("M" if typ == 27 else "L", struct.unpack_from("<ii", data, pos + 8)))
        elif typ == 86:
            n = struct.unpack_from("<I", data, pos + 24)[0]
            out.append(("P", [struct.unpack_from("<hh", data, pos + 28 + 4 * k) for k in range(n)]))
        pos += size
    return out


def put(o, name, v): o._oleobj_.Invoke(o._oleobj_.GetIDsOfNames(name), 0, 4, 0, v)


lab = Lab(visible=True); res = dict(y=Y)
try:
    sh, ch, ds = graph_xy(lab, Y, X)
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    t = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Add", 3, 6))
    put(t, "DisplayEquation", True)
    lbl = wc.Dispatch(getm(t, "DataLabel")); put(lbl, "NumberFormat", "0.000000000000000E+00")
    res["label"] = getm(lbl, "Text")
    put(lbl, "Font", None) if False else None
    sh.OLEFormat.DoVerb(1); time.sleep(2); lab.p.Windows(1).Activate(); time.sleep(1)
    tag = "f5_graph_trend"
    pic, e = P.emf_paste(lab, sh, tag); pic.Delete()
    data = open(os.path.join(P.OUT, tag + ".emf"), "rb").read()
finally:
    lab.close()

# check 3
exact = lagrange_coeffs(X, Y)
import re
nums = [float(v.replace(" ", "")) for v in re.findall(r"[-+]?\s*\d\.\d+E[-+]\d+", res["label"].replace("- ", "-").replace("+ ", "+"))]
res["label_coeffs"] = nums
res["exact_coeffs"] = [str(c) for c in exact]
res["coeff_rel_err"] = [abs(a - float(c)) / max(abs(float(c)), 1e-300) for a, c in zip(nums, exact)]
print("label", nums); print("exact", [str(c) for c in exact]); print("rel err", [f"{v:.2e}" for v in res["coeff_rel_err"]])

# check 4
recs = gdi_records(data)
polys = [r[1] for r in recs if r[0] == "P"]
runs, cur = [], []
for k, v in recs:
    if k == "M": cur = [v]; runs.append(cur)
    elif k == "L" and cur is not None: cur.append(v)
trend = max(runs, key=len)
res["n_polys"] = len(polys); res["trend_vertices"] = len(trend)
cents = [np.mean(np.array(p, float), 0) for p in polys]
# markers: the 7 polygons with the smallest area
def area(p):
    p = np.array(p, float); return 0.5 * abs(np.dot(p[:, 0], np.roll(p[:, 1], 1)) - np.dot(p[:, 1], np.roll(p[:, 0], 1)))
mk = sorted(range(len(polys)), key=lambda i: area(polys[i]))[:7]
M = np.array(sorted([cents[i] for i in mk], key=lambda c: c[0]))
ax, bx = np.polyfit(X, M[:, 0], 1); ay, by = np.polyfit(Y, M[:, 1], 1)
res["marker_fit_resid_dev"] = [float(np.abs(ax * np.array(X) + bx - M[:, 0]).max()), float(np.abs(ay * np.array(Y) + by - M[:, 1]).max())]
T = np.array(trend, float)
xd = (T[:, 0] - bx) / ax
pe = np.polyval([float(c) for c in exact], xd)
dev_y = ay * pe + by - T[:, 1]
res["trend_x_range"] = [float(xd.min()), float(xd.max())]
res["trend_dev_device_units"] = dict(max=float(np.abs(dev_y).max()), rms=float(np.sqrt(np.mean(dev_y ** 2))))
res["device_units_per_data_y"] = float(ay); res["device_units_per_data_x"] = float(ax)
print({k: res[k] for k in ("n_polys", "trend_vertices", "marker_fit_resid_dev", "trend_x_range", "trend_dev_device_units", "device_units_per_data_x", "device_units_per_data_y")})
json.dump(res, open("f5_graph_trend.json", "w"), indent=1)
