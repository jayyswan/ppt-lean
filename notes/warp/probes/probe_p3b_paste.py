"""Probe P3b: copy a bevelled orthographic 3-D shape and PasteSpecial in every data type; report what comes back
(shape type, picture/vector, SVG convertibility). COM; own presentation."""
import json, os, tempfile, time
from warplab import Lab
lab = Lab(visible=True); out = {}
try:
    sh = lab.s.Shapes.AddShape(9, 200, 120, 220, 160); td = sh.ThreeD
    td.Visible = -1; td.SetPresetCamera(1); td.RotationX = 25; td.RotationY = 30
    td.BevelTopType = 3; td.BevelTopDepth = 20; td.BevelTopInset = 20; td.Depth = 30
    for dt in range(0, 20):
        n0 = lab.s.Shapes.Count
        try:
            sh.Copy(); time.sleep(0.3)
            r = lab.s.Shapes.PasteSpecial(dt)
            n1 = lab.s.Shapes.Count
            if n1 > n0:
                ns = lab.s.Shapes.Item(n1)
                rec = dict(type=ns.Type, name=ns.Name)
                try:
                    p = os.path.join(tempfile.gettempdir(), f"p3b_{dt}.svg"); ns.Export(p, 6)
                    s = open(p, encoding="utf8", errors="replace").read()
                    rec.update(svg_path=s.count("<path"), svg_image=s.count("<image"))
                except Exception as e: rec["svg_err"] = repr(e)[:50]
                try: rec["nodes"] = ns.Nodes.Count
                except Exception: pass
                out[dt] = rec; print(dt, rec)
                ns.Delete()
            else: out[dt] = "no shape"
        except Exception as e:
            out[dt] = repr(e)[:60]
finally:
    json.dump(out, open("p3b_paste.json", "w"), indent=1, default=str); lab.close()
