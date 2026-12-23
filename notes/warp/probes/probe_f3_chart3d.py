"""Batch 2, F3: chart 3-D. Is the chart engine's 3-D output vector, and is it projective?

For 3-D Line, Area, Column, Pie (built-in sample data; COM sets rotation, elevation, perspective,
Right angle axes off; the same values are reachable by the Format Chart Area > 3-D Rotation
spinners): copy, Paste Special as EMF, dissect. Optional back-wall/floor picture fill (grid SVG).

Projectivity test on vector output: straight 3-D edges that are parallel in the chart (column
verticals, wall/floor grid lines) map to lines that are concurrent at one vanishing point under a
perspective map, and parallel under an affine map. Reported: the spread of pairwise intersections
of the column vertical edges, and the angle spread of those edges.

Usage: py probe_f3_chart3d.py [persp] -> f3_chart3d.json, EMFs in %TEMP%\\svgfill (prefix f3_)
"""
import json, os, sys, time, itertools
import numpy as np
from warplab import Lab
import probe_svgfill as P
import probe_svgfill_matrix as M
from emfparse import dissect

TYPES = {"3DLine": -4101, "3DArea": -4098, "3DColumn": -4100, "3DPie": -4102}
PERSP = int(sys.argv[1]) if len(sys.argv) > 1 else 60


def setup_chart(lab, xltype, wallfill):
    sh = lab.s.Shapes.AddChart2(-1, xltype, 80, 40, 640, 440)
    ch = sh.Chart
    try:
        ch.ChartData.Activate(); time.sleep(1.0); ch.ChartData.Workbook.Close()
    except Exception:
        pass
    if xltype != -4102:
        ch.RightAngleAxes = False
    ch.Rotation = 35
    ch.Elevation = 25
    try: ch.Perspective = PERSP
    except Exception as e: print("perspective", e)
    if wallfill and xltype != -4102:
        for el in (ch.BackWall, ch.SideWall, ch.Floor):
            try: el.Format.Fill.UserPicture(M.GRID)
            except Exception as e: print("wallfill", e)
    return sh


def edges(paths):
    """All straight segments of all paths, as (p, q)."""
    segs = []
    for p in paths:
        for a, b in zip(p, p[1:]):
            if (b[2] & 0x7) == 1:
                segs.append((np.array(a[:2]), np.array(b[:2])))
    return segs


def vertical_concurrency(paths, tol_deg=25):
    """Near-vertical segments longer than 15 units: angle spread and intersection spread."""
    segs = [(p, q) for p, q in edges(paths) if np.linalg.norm(q - p) > 15]
    vert = []
    for p, q in segs:
        d = q - p; ang = np.degrees(np.arctan2(d[0], d[1])) % 180
        if ang > 90: ang -= 180
        if abs(ang) < tol_deg: vert.append((p, q, ang))
    # dedupe identical lines
    uniq = []
    for p, q, a in vert:
        if not any(np.allclose(p, u[0], atol=0.01) and np.allclose(q, u[1], atol=0.01) for u in uniq):
            uniq.append((p, q, a))
    angs = [a for _, _, a in uniq]
    X = []
    for (p1, q1, a1), (p2, q2, a2) in itertools.combinations(uniq, 2):
        if abs(a1 - a2) < 1e-4: continue
        d1, d2 = q1 - p1, q2 - p2
        A = np.array([d1, -d2]).T
        try: t = np.linalg.solve(A, p2 - p1)
        except np.linalg.LinAlgError: continue
        X.append(p1 + t[0] * d1)
    X = np.array(X) if X else np.zeros((0, 2))
    return dict(n_vertical=len(uniq), angle_min=min(angs, default=None), angle_max=max(angs, default=None),
                n_pairs=len(X),
                intersections_median=np.median(X, 0).round(2).tolist() if len(X) else None,
                intersections_iqr=(np.percentile(X, 75, 0) - np.percentile(X, 25, 0)).round(2).tolist()
                if len(X) else None)


if __name__ == "__main__":
    lab = Lab(visible=True)
    M.make_grid(M.GRID)
    res = []
    try:
        for name, xl in TYPES.items():
            for wall in ([False, True] if name != "3DPie" else [False]):
                tag = f"f3_{name}_p{PERSP}_{'wall' if wall else 'plain'}"
                rec = dict(chart=name, perspective=PERSP, wallfill=wall)
                try:
                    sh = setup_chart(lab, xl, wall)
                    ch = sh.Chart
                    rec["read_back"] = dict(rot=ch.Rotation, elev=ch.Elevation,
                                            persp=ch.Perspective,
                                            right_angle=(ch.RightAngleAxes if xl != -4102 else None))
                    pic, e = P.emf_paste(lab, sh, tag)
                    rec["emf"] = {k: e.get(k) for k in ("emf_bytes", "dissect", "nested")}
                    data = open(os.path.join(P.OUT, tag + ".emf"), "rb").read()
                    d = dissect(data)
                    rec["n_paths"] = len(d["paths"])
                    rec["transforms"] = d["transforms"][:6]
                    if d["paths"]:
                        rec["vertical_edges"] = vertical_concurrency(d["paths"])
                        json.dump(d["paths"], open(os.path.join(P.OUT, tag + "_paths.json"), "w"))
                    pic.Delete(); sh.Delete()
                except Exception as ex:
                    rec["error"] = repr(ex)[:300]
                    for s in list(lab.s.Shapes): s.Delete()
                print(json.dumps(rec, default=str)[:900])
                res.append(rec)
    finally:
        lab.close()
    json.dump(res, open(f"f3_chart3d_p{PERSP}.json", "w"), indent=1, default=str)
