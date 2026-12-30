"""Probe 43: two routes that put an arbitrary curve under the text warp, scored against the
ruled-map model (warplab.model_fn / score: flat outline mapped by the model vs the warped bake).

  font   the curve is part of a glyph outline (curvefont.py, session-loaded font PptcCurve):
         exact carrier, the warp acts on the curve itself.
  dots   PowerPoint-only approximation: one small dot glyph per sample point, one paragraph per
         dot, x by Left Indent and the y step by Line Spacing "Exactly" (both UI fields).

Usage: py probe_curve_routes.py [PRESET ...]   (default textArchUpPour textInflate textWave1)
       -> curve_routes.json, renders in %TEMP%\\svgfill
"""
import json, os, sys
import numpy as np
from warplab import Lab, WARP_ID, nodes, dense, model_fn, score, inkbox
import curvefont

OUT = os.path.join(os.environ["TEMP"], "svgfill")
FONT = os.path.join(OUT, "PptcCurve2.otf")


def bezier_samples(curve, n_per=12):
    pts = []
    p0 = np.array(curve[0], float)
    for c1, c2, p3 in curve[1:]:
        c1, c2, p3 = map(lambda q: np.array(q, float), (c1, c2, p3))
        for t in np.linspace(0, 1, n_per, endpoint=False):
            pts.append((1 - t) ** 3 * p0 + 3 * t * (1 - t) ** 2 * c1 + 3 * t * t * (1 - t) * c2 + t ** 3 * p3)
        p0 = p3
    pts.append(p0)
    return np.array(pts)


def font_box(lab):
    tb = lab.textbox("A", font=curvefont.FAMILY, size=200, box=(80, 60, 560, 320), ea=False)
    return tb


def dots_box(lab, scale=0.36, dot_size=8, n_per=12):
    """Samples of curvefont.CURVE (font units, y up) at `scale` pt per unit, as dots."""
    P = bezier_samples(curvefont.CURVE, n_per) * scale
    P[:, 1] = P[:, 1].max() - P[:, 1]                 # y down
    order = np.argsort(P[:, 1], kind="stable")
    P = P[order]
    tb = lab.textbox("\r".join(["●"] * len(P)), font="Segoe UI Symbol", size=dot_size,
                     box=(80, 60, 560, 320))
    ys = np.maximum(np.diff(np.concatenate([[P[0, 1]], P[:, 1]])), 0.0)
    for i in range(len(P)):
        pf = tb.TextFrame2.TextRange.GetParagraphs(i + 1, 1).ParagraphFormat
        pf.LeftIndent = float(round(P[i, 0], 2))
        pf.FirstLineIndent = 0
        pf.LineRuleWithin = 0
        pf.SpaceWithin = float(round(max(ys[i], 0.01), 2)) if i else float(dot_size)
        pf.SpaceBefore = 0; pf.SpaceAfter = 0
    return tb, P


def run(lab, route, preset):
    tb, P = (font_box(lab), None) if route == "font" else dots_box(lab)
    flat = lab.bake(tb, flat=True)
    tb.TextFrame2.WarpFormat = WARP_ID[preset]
    tb.Export(os.path.join(OUT, f"route_{route}_{preset}.png"), 2)
    warped = lab.bake(tb, warp=preset)
    box = (tb.Left, tb.Top, tb.Width, tb.Height)
    ink = inkbox(flat)
    best = None
    for mode in ("param", "arclen", "visual"):
        if route == "dots":
            F = model_fn(preset, box, ink, mode)
            cf = np.array([dense(q, 20).mean(0) for q in flat])
            cw = np.array([dense(q, 20).mean(0) for q in warped])
            from scipy.spatial import cKDTree
            d = cKDTree(cw).query(np.array([F(c) for c in cf]))[0]
            s = dict(edge_rms=float(np.sqrt((d ** 2).mean())), centroid_err_max=float(d.max()),
                     centroid_err_rms=float(np.sqrt((d ** 2).mean())))
            if best is None or s["edge_rms"] < best[1]["edge_rms"]:
                best = (mode, s)
            continue
        try:
            s = score(model_fn(preset, box, ink, mode), flat, warped)
        except Exception as e:
            print('score', mode, repr(e)[:200]); continue
        if best is None or s["edge_rms"] < best[1]["edge_rms"]:
            best = (mode, s)
    rec = dict(route=route, preset=preset, n_subpaths_flat=len(flat), n_subpaths_warped=len(warped),
               mode=best and best[0], **(best[1] if best else {}))
    # dots: centroid of each warped dot vs the model image of its flat centroid
    if False:
        F = model_fn(preset, box, ink, best[0])
        cf = np.array([dense(s, 20).mean(0) for s in flat])
        cw = np.array([dense(s, 20).mean(0) for s in warped])
        from scipy.spatial import cKDTree
        d = cKDTree(cw).query(np.array([F(c) for c in cf]))[0]
        rec["centroid_err_max"], rec["centroid_err_rms"] = float(d.max()), float(np.sqrt((d ** 2).mean()))
    tb.Delete()
    return rec


if __name__ == "__main__":
    presets = sys.argv[1:] or ["textArchUpPour", "textInflate", "textWave1"]
    curvefont.install(FONT)
    lab = Lab(visible=True)
    res = []
    try:
        for pr in presets:
            for route in ("font", "dots"):
                try:
                    r = run(lab, route, pr)
                except Exception as e:
                    r = dict(route=route, preset=pr, error=repr(e)[:300])
                print(json.dumps(r)); res.append(r)
    finally:
        lab.close()
        curvefont.uninstall(FONT)
    json.dump(res, open("curve_routes.json", "w"), indent=1)
