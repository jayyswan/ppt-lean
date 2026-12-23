"""Probe P2: do compound / dashed / round-dot strokes on a strongly curved Bezier export as
pens (parallel offsets of the centreline) or as new geometry? Read the EMF+ pen objects from Shape.Export.
COM creates and exports (observation)."""
import os, json, struct, tempfile
from warplab import Lab
from emfparse import dissect
lab = Lab(visible=True); T = tempfile.gettempdir(); out = {}
FL = [(1, "xform"), (2, "startcap"), (4, "endcap"), (8, "join"), (0x10, "miter"), (0x20, "linestyle"),
      (0x40, "dashcap"), (0x80, "dashoff"), (0x100, "dashes"), (0x200, "align"), (0x400, "compound")]
def pens(data):
    res = []; pos = 0
    while pos + 8 <= len(data):
        typ, size = struct.unpack_from("<II", data, pos)
        if size < 8: break
        if typ == 70 and data[pos + 12:pos + 16] == b"EMF+":
            blen = struct.unpack_from("<I", data, pos + 8)[0]; q, end = pos + 16, pos + 12 + blen
            while q + 12 <= end:
                t, fl, sz, dsz = struct.unpack_from("<HHII", data, q)
                if sz < 12: break
                if t == 0x4008 and ((fl >> 8) & 0x7F) == 2:
                    b = data[q + 12:q + 12 + dsz]; ver, ptype = struct.unpack_from("<II", b, 0)
                    pf, unit = struct.unpack_from("<II", b, 8); w = struct.unpack_from("<f", b, 16)[0]; o = 20; d = dict(width=w)
                    for bit, nm in FL:
                        if not pf & bit: continue
                        if nm == "xform": d[nm] = struct.unpack_from("<6f", b, o); o += 24
                        elif nm in ("startcap", "endcap", "join", "linestyle", "dashcap", "align"): d[nm] = struct.unpack_from("<i", b, o)[0]; o += 4
                        elif nm in ("miter", "dashoff"): d[nm] = round(struct.unpack_from("<f", b, o)[0], 4); o += 4
                        elif nm == "dashes":
                            n = struct.unpack_from("<I", b, o)[0]; d[nm] = [round(x, 3) for x in struct.unpack_from(f"<{n}f", b, o + 4)]; o += 4 + 4 * n
                        elif nm == "compound":
                            n = struct.unpack_from("<I", b, o)[0]; d[nm] = [round(x, 4) for x in struct.unpack_from(f"<{n}f", b, o + 4)]; o += 4 + 4 * n
                    res.append(d)
                q += sz
        pos += size
    return res
try:
    cases = {"single": dict(style=1, dash=1), "double": dict(style=2, dash=1), "thickthin": dict(style=3, dash=1),
             "thinthick": dict(style=4, dash=1), "triple": dict(style=5, dash=1),
             "roundDot": dict(style=1, dash=3), "dash": dict(style=1, dash=4), "longDash": dict(style=1, dash=7)}
    for nm, c in cases.items():
        for s in list(lab.s.Shapes): s.Delete()
        fb = lab.s.Shapes.BuildFreeform(1, 120, 400)           # msoEditingCorner
        fb.AddNodes(1, 1, 120, 100, 560, 100, 560, 400)       # msoSegmentCurve, msoEditingCorner: cubic
        sh = fb.ConvertToShape(); sh.Fill.Visible = 0
        sh.Line.Weight = 24; sh.Line.Style = c["style"]; sh.Line.DashStyle = c["dash"]
        p = os.path.join(T, f"p2_{nm}.emf")
        if os.path.exists(p): os.remove(p)
        sh.Export(p, 5)
        data = open(p, "rb").read(); d = dissect(data)
        out[nm] = dict(size=len(data), emfp=d["emfp"], pens=pens(data), npaths=len(d["paths"]),
                       path_sizes=[len(x) for x in d["paths"]])
        print(nm, out[nm]["emfp"].get("DrawPath"), out[nm]["emfp"].get("FillPath"), out[nm]["pens"], out[nm]["path_sizes"])
finally:
    json.dump(out, open("p2_strokes.json", "w"), indent=1, default=str)
    lab.close()
