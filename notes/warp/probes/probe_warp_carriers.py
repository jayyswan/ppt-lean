"""Probe 42: what, besides glyph outlines, does the text warp actually bend?

Goal: apply a text warp to an arbitrary curve. The warp acts only on geometry the text engine
lays out, so each test puts one candidate "carrier" into warped text (Inflate, which bends every
horizontal line) and checks whether the carrier comes out bent:
  underline   single / wavy / double-wavy underline and strikethrough under the warp
  bullet      picture bullet (grid picture) and character bullet
  equation    an inline equation in the warped box
  export      the picture-filled warped text through Paste SVG, Save as PDF, Paste PNG
Evidence: Shape.Export PNG (renders), Merge-Shapes bake (vector outline, subpath count and
whether the underline band's nodes stay on one horizontal line), the PDF's vector drawings.

Usage: py probe_warp_carriers.py [TEST ...]  -> warp_carriers.json, PNGs in %TEMP%\\svgfill
"""
import json, os, re, sys, tempfile, time
import numpy as np
from warplab import Lab, WARP_ID, nodes, dense
import probe_svgfill as P

OUT = P.OUT
GRID_SVG = os.path.join(OUT, "grid.svg")
GRID_PNG = os.path.join(OUT, "grid.png")
WARP = "textInflate"
RES = {}


def box(lab, text="███", size=120):
    tb = lab.textbox(text, size=size, box=(80, 60, 560, 320))
    tb.Name = "TXT"
    return tb


def straightness(subs):
    """For each baked subpath: vertical spread of its nodes relative to its width. A straight
    horizontal band (unwarped underline) has spread ~ its thickness; a bent one much more."""
    out = []
    for s in subs:
        n = nodes(s)
        out.append(dict(n=len(n), w=round(float(np.ptp(n[:, 0])), 1), h=round(float(np.ptp(n[:, 1])), 1),
                        y=round(float(n[:, 1].mean()), 1)))
    return out


def t_underline(lab):
    import pythoncom
    res = {}
    for nm, setter in [("single", lambda f: setattr(f, "UnderlineStyle", 2)),
                       ("wavy", lambda f: setattr(f, "UnderlineStyle", 15)),
                       ("wavydouble", lambda f: setattr(f, "UnderlineStyle", 17)),
                       ("strike", lambda f: setattr(f, "Strike", 1))]:
        tb = box(lab)
        f = tb.TextFrame2.TextRange.Font
        try:
            setter(f)
        except Exception as e:
            res[nm] = dict(error=repr(e)[:200]); tb.Delete(); continue
        flat = lab.bake(tb, flat=True)
        tb.TextFrame2.WarpFormat = WARP_ID[WARP]
        tb.Export(os.path.join(OUT, f"car_underline_{nm}.png"), 2)
        warped = lab.bake(tb)
        res[nm] = dict(flat=straightness(flat), warped=straightness(warped))
        tb.Delete()
    return res


def t_bullet(lab):
    res = {}
    for nm in ("picture", "char"):
        tb = box(lab, "██", 120)
        pf = tb.TextFrame.TextRange.ParagraphFormat.Bullet
        try:
            pf.Visible = -1
            if nm == "picture":
                pf.Picture(GRID_PNG)
            else:
                pf.Character = 0x25A0   # black square from the text font
            pf.RelativeSize = 2.0
        except Exception as e:
            res[nm] = dict(error=repr(e)[:200]); tb.Delete(); continue
        tb.Export(os.path.join(OUT, f"car_bullet_{nm}_flat.png"), 2)
        tb.TextFrame2.WarpFormat = WARP_ID[WARP]
        tb.Export(os.path.join(OUT, f"car_bullet_{nm}.png"), 2)
        try:
            res[nm] = dict(warped=straightness(lab.bake(tb)))
        except Exception as e:
            res[nm] = dict(bake_error=repr(e)[:200])
        tb.Delete()
    return res


def t_equation(lab):
    tb = box(lab, "x", 120)
    tb.TextFrame.TextRange.Characters(1, 1).Select(); time.sleep(0.5)
    res = {}
    try:
        lab.app.CommandBars.ExecuteMso("EquationInsertNew"); time.sleep(1.5)
        lab.app.ActiveWindow.Selection.TextRange.InsertAfter("x^2+y^2 ")
        time.sleep(0.5)
    except Exception as e:
        res["insert_error"] = repr(e)[:200]
    x = lab.slide_xml()
    res["has_math"] = "a14:m" in x or "m:oMath" in x
    tb.TextFrame2.WarpFormat = WARP_ID[WARP]
    x2 = lab.slide_xml()
    res["warp_kept"] = "prstTxWarp" in x2
    res["warp_value"] = tb.TextFrame2.WarpFormat
    tb.Export(os.path.join(OUT, "car_equation.png"), 2)
    tb.Delete()
    return res


def t_export(lab):
    """Picture-filled warped text out through SVG paste, PDF, PNG paste."""
    import fitz
    res = {}
    tb = box(lab, "█", 200)
    P.fill_text(tb, GRID_SVG)
    tb.TextFrame2.WarpFormat = WARP_ID[WARP]
    # SVG paste
    pic = P.copy_paste(lab, tb, 12); pic.Name = "SVGOUT"
    z = P.save_zip(lab, "car_svgout")
    x = z.read("ppt/slides/slide1.xml").decode()
    px = P.shape_xml(x, "SVGOUT")
    files = [P.media_of(z, x, r) for r in re.findall(r'r:embed="(rId\d+)"', px)]
    svg = [f for f in files if f and f.endswith(".svg")]
    if svg:
        s = z.read("ppt/media/" + svg[0]).decode("utf-8", "replace")
        open(os.path.join(OUT, "car_svgout.svg"), "w", encoding="utf-8").write(s)
        res["svg"] = dict(bytes=len(s), paths=s.count("<path"), images=s.count("<image"),
                          clip=s.count("clipPath"), patterns=s.count("<pattern"))
    pic.Delete()
    # PNG paste
    pic = P.copy_paste(lab, tb, 6); pic.Delete()
    # PDF of the slide
    pdf = os.path.join(OUT, "car_export.pdf")
    if os.path.exists(pdf): os.remove(pdf)
    lab.p.SaveCopyAs(pdf, 32)
    doc = fitz.open(pdf); pg = doc[0]
    dr = pg.get_drawings()
    kinds = {}
    straight = curved = 0
    for d in dr:
        for it in d["items"]:
            kinds[it[0]] = kinds.get(it[0], 0) + 1
            if it[0] == "l":
                p, q = it[1], it[2]
                straight += 1
            if it[0] == "c": curved += 1
    res["pdf"] = dict(drawings=len(dr), items=kinds, images=len(pg.get_images()),
                      xobjects=len(pg.get_xobjects()) if hasattr(pg, "get_xobjects") else None)
    pg.get_pixmap(dpi=60).save(os.path.join(OUT, "car_export_pdf.png"))
    tb.Delete()
    return res


def t_misc(lab):
    """Highlight, rotated/stacked text direction, and equation structures under the warp."""
    res = {}
    # highlight (yellow) on spaces between two dots
    tb = lab.textbox("." + " " * 8 + ".", size=72, box=(80, 60, 560, 320))
    try:
        tb.TextFrame2.TextRange.GetCharacters(2, 8).Font.Highlight.RGB = 0x00FFFF
        tb.TextFrame2.WarpFormat = WARP_ID["textArchUpPour"]
        tb.Export(os.path.join(OUT, "misc_highlight.png"), 2)
        res["highlight"] = dict(warped_subpaths=len(lab.bake(tb)))
    except Exception as e:
        res["highlight"] = repr(e)[:200]
    tb.Delete()
    # text direction: 2 = rotate 270, 3 = rotate 90 (msoTextOrientationUpward / Downward), 5 stacked
    for nm, o in [("up", 2), ("down", 3), ("stacked", 5)]:
        tb = box(lab, "▲▶", 120)
        try:
            tb.TextFrame2.Orientation = o
            tb.TextFrame2.WarpFormat = WARP_ID["textInflate"]
            tb.Export(os.path.join(OUT, f"misc_orient_{nm}.png"), 2)
            res["orient_" + nm] = dict(orientation=tb.TextFrame2.Orientation, warp=tb.TextFrame2.WarpFormat)
        except Exception as e:
            res["orient_" + nm] = repr(e)[:200]
        tb.Delete()
    # equation structures typed in linear format, then built up
    for nm, lin in [("frac", "(a+b)/(c+d)"), ("sqrt", "\sqrt(abcdef)"), ("brace", "\overbrace(abcdefg)"),
                    ("box", "\rect(abcd)")]:
        tb = box(lab, "x", 72)
        try:
            tb.TextFrame.TextRange.Characters(1, 1).Select(); time.sleep(0.4)
            lab.app.CommandBars.ExecuteMso("EquationInsertNew"); time.sleep(1.2)
            sel = lab.app.ActiveWindow.Selection.TextRange
            sel.InsertAfter(lin + " "); time.sleep(0.4)
            try: lab.app.CommandBars.ExecuteMso("EquationProfessional"); time.sleep(0.8)
            except Exception: pass
            flat = tb.Export(os.path.join(OUT, f"misc_eq_{nm}_flat.png"), 2)
            tb.TextFrame2.WarpFormat = WARP_ID["textArchUpPour"]
            tb.Export(os.path.join(OUT, f"misc_eq_{nm}.png"), 2)
            res["eq_" + nm] = dict(warp=tb.TextFrame2.WarpFormat)
        except Exception as e:
            res["eq_" + nm] = repr(e)[:200]
        tb.Delete()
    return res


TESTS = dict(misc=t_misc, underline=t_underline, bullet=t_bullet, equation=t_equation, export=t_export)

if __name__ == "__main__":
    names = sys.argv[1:] or list(TESTS)
    lab = Lab(visible=True)
    try:
        for n in names:
            try:
                RES[n] = TESTS[n](lab)
            except Exception as e:
                RES[n] = dict(error=repr(e)[:300])
            print(n, json.dumps(RES[n])[:1500])
    finally:
        lab.close()
    old = json.load(open("warp_carriers.json")) if os.path.exists("warp_carriers.json") else {}
    old.update(RES)
    json.dump(old, open("warp_carriers.json", "w"), indent=1)
