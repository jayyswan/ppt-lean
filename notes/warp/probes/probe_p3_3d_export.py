"""Probe P3: which export routes turn a bevelled orthographic 3-D shape into VECTOR output?
COM builds the shape and exports (observation). EMF/WMF/PDF/SVG inspected for raster payload."""
import os, sys, json, tempfile, zipfile, re
from warplab import Lab
from emfparse import dissect, summary
lab = Lab(visible=True)
T = tempfile.gettempdir(); out = {}
try:
    sh = lab.s.Shapes.AddShape(9, 200, 120, 220, 160)     # oval
    sh.Fill.ForeColor.RGB = 0x4080FF
    td = sh.ThreeD
    td.Visible = -1
    td.SetPresetCamera(1)                                   # msoCameraOrthographicFront
    td.RotationX = 25; td.RotationY = 30
    td.BevelTopType = 3; td.BevelTopDepth = 20; td.BevelTopInset = 20      # circle bevel
    td.Depth = 30
    print("camera", td.PresetCamera, "bevel", td.BevelTopType, td.BevelTopDepth)
    for name, fn in (("shape_emf", lambda p: sh.Export(p, 5)), ("shape_wmf", lambda p: sh.Export(p, 4)),
                     ("slide_emf", lambda p: lab.s.Export(p, "EMF")), ("slide_svg", lambda p: lab.s.Export(p, "SVG")),
                     ("shape_svg", lambda p: sh.Export(p, 6))):
        ext = name.split("_")[1]; p = os.path.join(T, f"p3_{name}.{ext}")
        try:
            if os.path.exists(p): os.remove(p)
            fn(p); out[name] = dict(ok=os.path.exists(p), size=os.path.getsize(p) if os.path.exists(p) else 0)
        except Exception as e: out[name] = dict(error=repr(e)[:100])
        print(name, out[name])
    # PDF and SVG through SaveCopyAs
    for name, fmt, ext in (("pdf", 32, "pdf"), ("svg", 40, "svg")):
        p = os.path.join(T, f"p3_copy.{ext}")
        try:
            if os.path.exists(p): os.remove(p)
            lab.p.SaveCopyAs(p, fmt); out["copy_" + name] = dict(ok=os.path.exists(p), size=os.path.getsize(p) if os.path.exists(p) else 0)
        except Exception as e: out["copy_" + name] = dict(error=repr(e)[:100])
        print("copy", name, out["copy_" + name])
    for name in ("shape_emf", "slide_emf"):
        p = os.path.join(T, f"p3_{name}.emf")
        if os.path.exists(p):
            d = dissect(open(p, "rb").read(), keep_paths=False); out[name]["emf_summary"] = summary(d) if callable(summary) else None
            print(name, "records:", {k: v for k, v in d.items() if k in ("emr", "emfp", "kinds", "counts")} or list(d)[:6])
finally:
    json.dump(out, open("p3_3d_export.json", "w"), indent=1, default=str)
    lab.close()
