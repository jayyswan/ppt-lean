"""Batch 2, F1: does a text fill bend with the warp? Gap-filler for probes 41b/44 (SVGFILL.md),
which covered Inflate, Wave, Arch and Circle. Here: Triangle, Inflate (control) and Arch Up,
with grid SVG fill, tiled texture, and a gradient control. Reuses probe_svgfill_matrix.run.

Usage: py probe_f1_fill_warp.py  -> f1_fill_warp.json, PNGs in %TEMP%\\svgfill
Takes the screen (brings PowerPoint to the foreground for the screen grab).
"""
import json
import probe_svgfill_matrix as M
from warplab import Lab

WARPS = ["textTriangle", "textInflate", "textArchUp"]
VARIANTS = ["base", "tile", "gradient"]

if __name__ == "__main__":
    M.make_grid(M.GRID)
    lab = Lab(visible=True)
    lab.app.ActiveWindow.ViewType = 9
    res = []
    try:
        for w in WARPS:
            for v in VARIANTS:
                r = M.run(lab, v, warp=w)
                res.append(r)
                print(w, v, r.get("error") or r.get("verdict_emf"),
                      r.get("emf", {}).get("dissect", {}).get("objects"))
    finally:
        lab.close()
    json.dump(res, open("f1_fill_warp.json", "w"), indent=1)
