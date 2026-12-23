"""Probe P4b: node placement of other cyclic/radial SmartArt layouts in a stretched frame (read-only COM).
For each layout: fit an axis-aligned ellipse to node centres (a, b) and report the angular steps."""
import json, math
import numpy as np
from warplab import Lab
lab = Lab(visible=True); out = {}
WANT = ["Basic Radial", "Radial Cycle", "Gear", "Basic Venn", "Continuous Cycle", "Segmented Cycle", "Block Cycle",
        "Text Cycle", "Nondirectional Cycle", "Multidirectional Cycle", "Radial Venn", "Diverging Radial", "Cycle Matrix", "Basic Target"]
try:
    lays = {L.Name: L for L in lab.app.SmartArtLayouts}
    for nm in WANT:
        if nm not in lays: out[nm] = "layout not found"; print(nm, "not found"); continue
        for (W, H) in ((400, 400), (700, 250)):
            for s in list(lab.s.Shapes): s.Delete()
            try:
                sh = lab.s.Shapes.AddSmartArt(lays[nm], 50, 50, W, H); sa = sh.SmartArt
                while sa.AllNodes.Count < 6: sa.AllNodes.Add()
                while sa.AllNodes.Count > 6: sa.AllNodes(sa.AllNodes.Count).Delete()
                pts = []
                for i in range(1, sa.AllNodes.Count + 1):
                    ss = sa.AllNodes(i).Shapes
                    if ss.Count: n = ss(1); pts.append((n.Left + n.Width / 2, n.Top + n.Height / 2))
                P = np.array(pts)
                rec = dict(n=len(P), centres=[(round(x, 1), round(y, 1)) for x, y in P])
                if len(P) >= 4:
                    # try ring through the outer nodes (drop a node whose distance to centroid is smallest if a hub exists)
                    c = P.mean(0); d = np.hypot(*(P - c).T)
                    ring = P[d > 0.3 * d.max()] if d.min() < 0.3 * d.max() else P
                    cx, cy = ring.mean(0)
                    A = np.c_[(ring[:, 0] - cx) ** 2, (ring[:, 1] - cy) ** 2]
                    sol = np.linalg.lstsq(A, np.ones(len(ring)), rcond=None)[0]
                    if sol.min() > 0:
                        rec["ellipse_ab"] = (round(1 / math.sqrt(sol[0]), 2), round(1 / math.sqrt(sol[1]), 2))
                        rec["resid"] = round(float(np.abs(A @ sol - 1).max()), 4)
                out[f"{nm} {W}x{H}"] = rec
                print(nm, W, H, rec.get("ellipse_ab"), rec.get("resid"), "ring", len(ring) if len(P) >= 4 else "-")
            except Exception as e:
                out[f"{nm} {W}x{H}"] = repr(e)[:100]; print(nm, W, H, "ERR", repr(e)[:80])
finally:
    json.dump(out, open("p4b_layouts.json", "w"), indent=1, default=str)
    lab.close()
