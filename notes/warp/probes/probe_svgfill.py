"""Probe 41: warping a curve through a text picture fill.

Pipeline under test (the user's route):
  1. draw a curve (stroked Bezier, no fill);
  2. get it as SVG (Copy, Paste Special > Picture (SVG));
  3. use that SVG as the text fill (Text Fill > Picture) of a Full Block glyph;
  4. warp the text (Text Effects > Transform);
  5. Copy, Paste Special > Picture (Enhanced Metafile);
  6. recover the warped curve from the EMF (ungroup, or parse the EMF+).

For each variant this records what each stage actually produced: whether the fill kept the
SVG (svgBlip) or only a PNG, what the EMF holds (vector paths, a texture brush, a raster
DrawImage), and what Ungroup (Ctrl+Shift+G, "convert to drawing object") gives back.

COM drives the states (observation only; every step is a UI command, see the docstring
lines). Usage:
  py probe_svgfill.py [VARIANT ...]          -> svgfill.json, media in %TEMP%\\svgfill
Variants are named in VARIANTS below; default runs all.
"""
import json, os, re, sys, shutil, tempfile, time, zipfile
from warplab import Lab, WARP_ID
from emfparse import dissect, summary

OUT = os.path.join(tempfile.gettempdir(), "svgfill")
os.makedirs(OUT, exist_ok=True)

# S-shaped open cubic Bezier, two segments, in slide points
CURVE = [(100, 400), (160, 300), (220, 500), (280, 400), (340, 300), (400, 500), (460, 400)]


def save_zip(lab, tag):
    f = os.path.join(OUT, f"{tag}.pptx")
    if os.path.exists(f): os.remove(f)
    lab.p.SaveCopyAs(f)
    return zipfile.ZipFile(f)


def shape_xml(slide_xml, name):
    for m in re.finditer(r"<p:(sp|pic|grpSp)>.*?</p:\1>", slide_xml, re.S):
        if f'name="{name}"' in m.group(0): return m.group(0)
    return None


def media_of(z, slide_xml_part, rid):
    rels = z.read("ppt/slides/_rels/slide1.xml.rels").decode()
    m = re.search(r'Id="%s"[^>]*Target="\.\./media/([^"]+)"' % rid, rels) or \
        re.search(r'Target="\.\./media/([^"]+)"[^>]*Id="%s"' % rid, rels)
    return m and m.group(1)


PASTE_TRIES = []


def copy_paste(lab, shape, dt):
    """Copy, then Paste Special with data type `dt`, retrying: the clipboard is filled
    asynchronously and an early paste fails with 'Clipboard is empty'."""
    last = None
    for k in range(8):
        try:
            shape.Copy(); time.sleep(0.4 + 0.4 * k)
            r = lab.s.Shapes.PasteSpecial(DataType=dt)(1)
            PASTE_TRIES.append(k + 1)
            return r
        except Exception as e:
            last = e
    raise last


def make_curve(lab, weight=4.0):
    import pythoncom, win32com.client as wc
    c = lab.s.Shapes.AddCurve(wc.VARIANT(pythoncom.VT_ARRAY | pythoncom.VT_R4,
                                         [[float(x), float(y)] for x, y in CURVE]))
    c.Name = "CURVE"
    c.Fill.Visible = 0
    c.Line.Weight = weight
    c.Line.ForeColor.RGB = 0
    return c


def svg_of_curve(lab, curve, tag, mode):
    """Return a path to an SVG of the curve. mode: 'paste' (Paste Special > SVG, UI) or
    'export' (Save as Picture, simulated by Shape.Export if available)."""
    pic = copy_paste(lab, curve, 12)
    pic.Name = "SVGPIC"
    z = save_zip(lab, tag + "_svgpic")
    x = z.read("ppt/slides/slide1.xml").decode()
    px = shape_xml(x, "SVGPIC")
    rids = re.findall(r'r:embed="(rId\d+)"', px)
    files = [media_of(z, x, r) for r in rids]
    svg = [f for f in files if f and f.endswith(".svg")]
    info = dict(pic_media=files, pic_frame=(pic.Left, pic.Top, pic.Width, pic.Height))
    if not svg:
        pic.Delete(); return None, info
    path = os.path.join(OUT, f"{tag}.svg")
    open(path, "wb").write(z.read("ppt/media/" + svg[0]))
    s = open(path, encoding="utf-8", errors="replace").read()
    info["svg_bytes"] = len(s)
    info["svg_has_path"] = "<path" in s
    info["svg_has_image"] = "<image" in s
    pic.Delete()
    return path, info


def fill_text(tb, pic_path, tile=False):
    f = tb.TextFrame2.TextRange.Font.Fill
    f.UserPicture(pic_path)
    if tile:
        f.TextureTile = -1


def emf_paste(lab, shape, tag):
    pic = copy_paste(lab, shape, 2)
    pic.Name = "EMFPIC"
    z = save_zip(lab, tag + "_emf")
    x = z.read("ppt/slides/slide1.xml").decode()
    px = shape_xml(x, "EMFPIC")
    rids = re.findall(r'r:embed="(rId\d+)"', px)
    files = [media_of(z, x, r) for r in rids]
    emf = [f for f in files if f and f.lower().endswith(".emf")]
    res = dict(media=files, frame=(pic.Left, pic.Top, pic.Width, pic.Height))
    if emf:
        data = z.read("ppt/media/" + emf[0])
        open(os.path.join(OUT, f"{tag}.emf"), "wb").write(data)
        d = dissect(data)
        res["emf_bytes"] = len(data)
        res["dissect"] = summary(d)
        for i, mf in enumerate(d["images"]):     # nested metafile (e.g. the SVG fill as EMF)
            res.setdefault("nested", []).append(summary(dissect(mf)))
            open(os.path.join(OUT, f"{tag}_nested{i}.emf"), "wb").write(mf)
    return pic, res


def ungroup(lab, pic, tag):
    """Ctrl+Shift+G on the EMF picture: convert to drawing object, then list the freeforms."""
    try:
        g = pic.Ungroup()
    except Exception as e:
        return dict(error=str(e)[:200])
    names = []
    def walk(sr):
        for i in range(1, sr.Count + 1):
            sh = sr.Item(i)
            if sh.Type == 6:  # group
                try:
                    walk(sh.Ungroup())
                except Exception:
                    names.append(sh.Name)
            else:
                names.append(sh.Name)
    walk(g)
    z = save_zip(lab, tag + "_ungroup")
    x = z.read("ppt/slides/slide1.xml").decode()
    shapes = []
    for n in names:
        sh = lab.s.Shapes(n)
        sx = shape_xml(x, n) or ""
        shapes.append(dict(name=n, type=sh.Type, nodes=(sh.Nodes.Count if sh.Type == 5 else None),
                           fill=("blip" if "<a:blipFill" in sx else "solid" if "<a:solidFill" in sx[:sx.find("</p:spPr>")]
                                 else "none"),
                           line=("<a:ln" in sx and "<a:noFill/></a:ln>" not in sx),
                           box=(round(sh.Left, 2), round(sh.Top, 2), round(sh.Width, 2), round(sh.Height, 2))))
    return dict(count=len(shapes), shapes=shapes)


VARIANTS = {
    # name: (fill source, warp, tile, glyph, font size)
    "svg_inflate": ("svg", "textInflate", False, "█", 200),
    "svg_none": ("svg", None, False, "█", 200),
    "png_inflate": ("png", "textInflate", False, "█", 200),
    "svg_wave": ("svg", "textWave1", False, "█", 200),
    "svg_tile_inflate": ("svg", "textInflate", True, "█", 200),
    "svg_inflate_text": ("svg", "textInflate", False, "MMMM", 120),
}


def run(name):
    src, warp, tile, glyph, size = VARIANTS[name]
    lab = Lab(visible=True)
    rec = dict(variant=name, src=src, warp=warp, tile=tile, glyph=glyph, size=size)
    try:
        c = make_curve(lab)
        if src == "svg":
            path, info = svg_of_curve(lab, c, name, "paste")
        else:
            path = os.path.join(OUT, f"{name}.png")
            c.Export(path, 2); info = dict(png=True)
        rec["svg_stage"] = info
        if not path:
            rec["fail"] = "no svg"; return rec
        tb = lab.textbox(glyph, size=size, box=(80, 60, 560, 320))
        tb.Name = "TXT"
        fill_text(tb, path, tile)
        if warp:
            tb.TextFrame2.WarpFormat = WARP_ID[warp]
        z = save_zip(lab, name + "_filled")
        x = z.read("ppt/slides/slide1.xml").decode()
        tx = shape_xml(x, "TXT")
        rpr = re.search(r"<a:rPr.*?</a:rPr>", tx, re.S)
        rpr = rpr.group(0) if rpr else ""
        rec["fill_stage"] = dict(blipFill="<a:blipFill" in rpr, svgBlip="svgBlip" in rpr,
                                 stretch="<a:stretch" in rpr, tile="<a:tile" in rpr,
                                 rotWithShape=re.findall(r'rotWithShape="(\d)"', rpr))
        c.Visible = 0
        tb.Export(os.path.join(OUT, f"{name}_render.png"), 2)
        pic, rec["emf_stage"] = emf_paste(lab, tb, name)
        rec["ungroup_stage"] = ungroup(lab, pic, name)
    except Exception as e:
        rec["error"] = repr(e)[:300]
    finally:
        lab.close()
    rec["paste_tries"] = list(PASTE_TRIES); PASTE_TRIES.clear()
    return rec


if __name__ == "__main__":
    names = sys.argv[1:] or list(VARIANTS)
    res = [run(n) for n in names]
    print(json.dumps(res, indent=1))
    json.dump(res, open("svgfill.json", "w"), indent=1)
