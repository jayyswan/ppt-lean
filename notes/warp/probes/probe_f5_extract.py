"""Batch 2, F5 extraction (no mouse): can a Microsoft Graph trendline be turned into an ordinary PowerPoint
curve, and can numbers be read off it with toolkit operations?

1. Graph 2-D column chart, 7 values (set by COM here, standing in for screen-locked drags), order-6
   polynomial trendline.
2. Copy > Paste Special EMF, then Ungroup repeatedly (the UI's Ctrl+Shift+G): list the resulting shapes,
   find the trendline freeform (most nodes) and the 7 column rectangles.
3. Map data -> slide coordinates from the columns (top edge = value, centre = category), and measure the
   trendline nodes against the exact interpolant (perpendicular distance, pt).
4. Read a number off the baked curve: Merge Shapes > Fragment with a thin horizontal rectangle at a
   chosen level; the fragment vertices where the curve crosses give x with p(x) = level.

Usage: py probe_f5_extract.py -> f5_extract.json
"""
import json, re, time, zipfile, os
from fractions import Fraction as Fr
import numpy as np
import win32com.client as wc
from warplab import Lab, _parse_geom, nodes
from _f5_common import getm, graph_xy

Y = [2.0, 5.0, 3.437, 4.0, 5.0, 2.0, 1.0]
X = list(range(1, 8))


def put(o, name, v): o._oleobj_.Invoke(o._oleobj_.GetIDsOfNames(name), 0, 4, 0, v)


def lagrange(X, Y):
    n = len(X); A = [[Fr(x) ** k for k in range(n - 1, -1, -1)] for x in X]
    b = [Fr(str(y)) for y in Y]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[p] = A[p], A[i]; b[i], b[p] = b[p], b[i]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i] / A[i][i]; A[r] = [a - f * c for a, c in zip(A[r], A[i])]; b[r] -= f * b[i]
    return [b[i] / A[i][i] for i in range(n)]


def flatten(sr):
    """Ungroup recursively; return the list of non-group shapes."""
    out = []
    for i in range(1, sr.Count + 1):
        s = sr.Item(i)
        if s.Type == 6:
            try: out += flatten(s.Ungroup())
            except Exception: out.append(s)
        else:
            out.append(s)
    return out


def paste_emf(lab, sh):
    for k in range(6):
        try:
            sh.Copy(); time.sleep(0.6)
            return lab.s.Shapes.PasteSpecial(2)(1)
        except Exception:
            time.sleep(0.8)
    raise RuntimeError("paste failed")


lab = Lab(visible=True); res = dict(y=Y)
try:
    sh, ch, ds = graph_xy(lab, Y, X, box=(60, 40, 640, 440), chart_type=51)
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    t = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Add", 3, 6))
    sh.OLEFormat.DoVerb(1); time.sleep(2); lab.p.Windows(1).Activate(); time.sleep(1)
    pic = paste_emf(lab, sh); pic.Left, pic.Top = sh.Left, sh.Top
    sh.Delete()
    g = pic.Ungroup()
    parts = flatten(g)
    res["n_parts"] = len(parts)
    res["part_types"] = {}
    for p in parts:
        k = f"type{p.Type}"; res["part_types"][k] = res["part_types"].get(k, 0) + 1
    # read freeform nodes from the saved XML (exact), keyed by shape name
    for i, p in enumerate(parts): p.Name = f"P{i}"
    lab.p.SaveCopyAs(lab.tmp)
    xml = zipfile.ZipFile(lab.tmp).read("ppt/slides/slide1.xml").decode()
    geo = {}
    for m in re.finditer(r"<p:sp>.*?</p:sp>", xml, re.S):
        nm = re.search(r'name="([^"]+)"', m.group(0)).group(1)
        off = re.search(r'<a:off x="(-?\d+)" y="(-?\d+)"/><a:ext cx="(\d+)" cy="(\d+)"/>', m.group(0))
        path = re.search(r'<a:path w="(\d+)" h="(\d+)"', m.group(0))
        if off and path and "<a:custGeom>" in m.group(0):
            subs = _parse_geom(m.group(0))
            sxy = np.vstack([nodes(sb) for sb in subs]) if subs else np.zeros((0, 2))
            cmds = "".join(c[0] for sb in subs for c in sb)
            geo[nm] = dict(pts=sxy, cmds=cmds)
    res["freeforms"] = {k: dict(n=len(v["pts"]), cmds=v["cmds"][:40]) for k, v in geo.items()}
    trend_name = max(geo, key=lambda k: len(geo[k]["pts"]))
    T = geo[trend_name]["pts"]
    res["trend"] = dict(name=trend_name, n_nodes=len(T), cmds=geo[trend_name]["cmds"][:20])
    # columns: filled shapes in the one fill colour that occurs exactly 7 times, tall enough to be bars
    info = []
    for p in parts:
        try: fv, rgb = p.Fill.Visible, p.Fill.ForeColor.RGB
        except Exception: fv, rgb = 0, None
        info.append(dict(name=p.Name, type=p.Type, L=p.Left, T=p.Top, W=p.Width, H=p.Height, fill=bool(fv), rgb=rgb))
    res["parts"] = info
    from collections import Counter
    cnt = Counter(d["rgb"] for d in info if d["fill"] and d["H"] > 20 and d["W"] > 10)
    col_rgb = next((c for c, n in cnt.items() if n == 7), None)
    res["column_rgb"] = col_rgb
    rects = [(d["L"] + d["W"] / 2, d["T"], d["T"] + d["H"], d["W"]) for d in info if d["fill"] and d["rgb"] == col_rgb and d["H"] > 20]
    rects.sort()
    res["n_columns_found"] = len(rects)
    if len(rects) >= 7:
        xc = np.array([r[0] for r in rects]); top = np.array([r[1] for r in rects]); base = np.median([r[2] for r in rects])
        ax_, bx_ = np.polyfit(X, xc, 1)
        ay_ = np.polyfit(Y, top, 1)[0]; by_ = np.polyfit(Y, top, 1)[1]
        res["map"] = dict(x_per_unit=ax_, x0=bx_, y_per_unit=ay_, y0=by_, base=float(base),
                          col_resid=[float(np.abs(ax_ * np.array(X) + bx_ - xc).max()), float(np.abs(ay_ * np.array(Y) + by_ - top).max())])
        ex = lagrange(X, Y); exf = [float(c) for c in ex]
        res["exact_coeffs"] = [str(c) for c in ex]
        xd = (T[:, 0] - bx_) / ax_
        pv = np.polyval(exf, xd); dpv = np.polyval(np.polyder(exf), xd)
        dev = ay_ * pv + by_ - T[:, 1]; slope = ay_ * dpv / ax_
        perp = dev / np.sqrt(1 + slope ** 2)
        res["trend_vs_exact_pt"] = dict(max=float(np.abs(perp).max()), rms=float(np.sqrt(np.mean(perp ** 2))),
                                        x_range=[float(xd.min()), float(xd.max())])
        # 4. read a number: fragment with a thin horizontal bar at level c
        c = 3.0
        yc = ay_ * c + by_
        bar = lab.s.Shapes.AddShape(1, T[:, 0].min() - 20, yc, T[:, 0].max() - T[:, 0].min() + 40, 0.01)
        bar.Name = "BAR"
        trend_shape = [p for p in parts if p.Name == trend_name][0]
        dup = trend_shape.Duplicate()(1); dup.Left, dup.Top = trend_shape.Left, trend_shape.Top; dup.Name = "TR2"
        n_before = lab.s.Shapes.Count
        try:
            lab.s.Shapes.Range(["TR2", "BAR"]).MergeShapes(4, bar)   # msoMergeFragment
            frags = [lab.s.Shapes(i) for i in range(1, lab.s.Shapes.Count + 1)]
            res["fragment_shapes_after"] = lab.s.Shapes.Count
            # crossings of the polyline with y = yc, from the node list directly (what Fragment computes)
            xs = []
            for (x0, y0), (x1, y1) in zip(T[:-1], T[1:]):
                if (y0 - yc) * (y1 - yc) <= 0 and y0 != y1:
                    xs.append(x0 + (yc - y0) * (x1 - x0) / (y1 - y0))
            xd_c = [(x - bx_) / ax_ for x in xs]
            roots = [r.real for r in np.roots(np.array(exf) - np.r_[np.zeros(6), c]) if abs(r.imag) < 1e-9 and 1 <= r.real <= 7]
            res["level"] = c; res["polyline_crossings_x"] = sorted(xd_c); res["exact_roots_in_1_7"] = sorted(roots)
        except Exception as e:
            res["fragment_error"] = repr(e)[:200]
    print(json.dumps({k: v for k, v in res.items() if k != "freeforms"}, indent=1, default=str)[:3000])
finally:
    json.dump(res, open("f5_extract.json", "w"), indent=1, default=str)
    lab.close()
