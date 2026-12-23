"""Probe P4a: SmartArt Basic Cycle in a non-square frame. Are node centres at equal parametric angle
on an ellipse, or equal arc length, or neither? COM reads node shape positions (observation)."""
import json, math, sys
import numpy as np
from warplab import Lab
lab = Lab(visible=True)
out = {}
try:
    lay = None
    for L in lab.app.SmartArtLayouts:
        if L.Name == "Basic Cycle": lay = L; break
    for (W, H) in ((400, 400), (600, 300), (700, 250)):
        for sh in list(lab.s.Shapes): sh.Delete()
        for N in (5, 8):
            for sh in list(lab.s.Shapes): sh.Delete()
            sh = lab.s.Shapes.AddSmartArt(lay, 50, 50, W, H)
            sa = sh.SmartArt
            while sa.AllNodes.Count < N: sa.AllNodes.Add()
            while sa.AllNodes.Count > N: sa.AllNodes(sa.AllNodes.Count).Delete()
            pts = []
            for i in range(1, sa.AllNodes.Count + 1):
                s = sa.AllNodes(i).Shapes
                if s.Count == 0: continue
                n = s(1); pts.append((n.Left + n.Width / 2, n.Top + n.Height / 2, n.Width, n.Height))
            P = np.array([(p[0], p[1]) for p in pts])
            # fit ellipse centre / semi-axes by least squares on axis-aligned ellipse
            cx, cy = P.mean(0)
            A = np.c_[(P[:, 0] - cx) ** 2, (P[:, 1] - cy) ** 2]
            sol = np.linalg.lstsq(A, np.ones(len(P)), rcond=None)[0]
            a, b = 1 / math.sqrt(sol[0]), 1 / math.sqrt(sol[1])
            ang = [math.atan2((p[1] - cy) / b, (p[0] - cx) / a) for p in P]
            d = np.diff(np.unwrap(ang + [ang[0] + 2 * math.pi * (1 if ang[-1] > ang[0] else -1)]))
            out[f"{W}x{H} N={N}"] = dict(frame=(sh.Left, sh.Top, sh.Width, sh.Height), centre=(cx, cy), a=a, b=b,
                                        node_size=pts[0][2:], param_angle_steps_deg=[round(math.degrees(x), 3) for x in d],
                                        centres=[(round(p[0], 2), round(p[1], 2)) for p in pts])
            print(f"{W}x{H} N={N}: a={a:.2f} b={b:.2f} param-angle steps (deg) {out[f'{W}x{H} N={N}']['param_angle_steps_deg']}")
finally:
    json.dump(out, open("p4_cycle.json", "w"), indent=1)
    lab.close()
