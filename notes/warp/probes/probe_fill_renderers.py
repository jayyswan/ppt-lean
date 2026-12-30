"""Probe 44: does ANY PowerPoint renderer bend a text fill through the warp?

Fills are the only way arbitrary geometry gets inside text, so this tests every renderer and
fill kind on Inflate text whose fill is a straight-line grid. A bent grid in any output means
that renderer applies the warp to the fill.

Renderers: normal view (screen), Slide Show (screen), Shape.Export, Slide.Export, print to
XPS (vector XML) and to Microsoft Print to PDF, real 3-D text (depth + bevel + rotation, set on
the text's own 3-D format and checked in the XML).
Fills: picture (SVG, PNG), tiled picture, pattern, linear gradient, path ("shape") gradient.

Usage: py probe_fill_renderers.py [CASE ...]   -> fill_renderers.json, PNGs in %TEMP%\\svgfill
Takes the screen.
"""
import ctypes, json, os, re, sys, time, glob, zipfile
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import win32gui, win32con
from PIL import ImageGrab
from warplab import Lab, WARP_ID
import probe_svgfill as P
import probe_svgfill_matrix as M

OUT = P.OUT
GRID_SVG, GRID_PNG = os.path.join(OUT, "grid.svg"), os.path.join(OUT, "grid.png")


def textbox(lab, fill, three_d=False):
    tb = lab.textbox("█", size=200, box=(80, 60, 560, 320)); tb.Name = "TXT"
    f = tb.TextFrame2.TextRange.Font.Fill
    if fill == "svg": f.UserPicture(GRID_SVG)
    elif fill == "png": f.UserPicture(GRID_PNG)
    elif fill == "tile": f.UserTextured(GRID_PNG)
    elif fill == "pattern": f.Patterned(11)                      # wide horizontal-ish pattern
    elif fill == "linear":
        f.TwoColorGradient(2, 1)                                   # vertical gradient
        f.ForeColor.RGB = 0xFF0000; f.BackColor.RGB = 0x00FF00
    elif fill == "pathgrad":
        f.TwoColorGradient(7, 1)                                   # msoGradientFromCenter
        f.ForeColor.RGB = 0xFF0000; f.BackColor.RGB = 0x00FF00
    tb.TextFrame2.WarpFormat = WARP_ID["textInflate"]
    if three_d:
        t = tb.TextFrame2.ThreeD
        t.Visible = -1
        t.Depth = 30
        t.BevelTopType = 3; t.BevelTopDepth = 6; t.BevelTopInset = 6
        t.RotationX = 25; t.RotationY = 10
    return tb


def xml_flags(lab):
    x = P.shape_xml(lab.slide_xml(), "TXT") or ""
    return dict(sp3d="<a:sp3d" in x, scene3d="<a:scene3d" in x, bodyPr_3d=bool(re.search(r"<a:bodyPr.*?<a:sp3d", x, re.S)),
                fill=re.findall(r"<a:(blipFill|pattFill|gradFill|solidFill)", x)[:3])


def grab_normal(lab, tb, path):
    M.screen_grab(lab, tb, path)


def grab_show(lab, path):
    ss = lab.p.SlideShowSettings
    ss.ShowType = 1
    w = ss.Run(); time.sleep(3.0)
    hwnd = win32gui.FindWindow("screenClass", None)
    try:
        r = win32gui.GetWindowRect(hwnd); ImageGrab.grab(r, all_screens=True).save(path)
    finally:
        w.View.Exit(); time.sleep(1.0)


def print_to(lab, printer, path):
    for f in glob.glob(path + "*"):
        os.remove(f)
    po = lab.p.PrintOptions
    po.ActivePrinter = printer
    lab.p.PrintOut(From=1, To=1, PrintToFile=path)
    for _ in range(40):
        if os.path.exists(path) and os.path.getsize(path) > 0: break
        time.sleep(0.5)
    time.sleep(2)
    return os.path.exists(path)


def xps_info(path):
    z = zipfile.ZipFile(path)
    pages = [n for n in z.namelist() if n.lower().endswith(".fpage")]
    x = z.read(pages[0]).decode("utf-8", "replace")
    return dict(paths=x.count("<Path"), imagebrush=x.count("ImageBrush"), visualbrush=x.count("VisualBrush"),
                lineargrad=x.count("LinearGradientBrush"), radialgrad=x.count("RadialGradientBrush"),
                transforms=re.findall(r'(?:RenderTransform|Transform)="([^"]+)"', x)[:6],
                images=[n for n in z.namelist() if re.search(r"\.(png|jpg|jpeg|tif|wdp)$", n, re.I)])


def pdf_info(path):
    import pymupdf
    d = pymupdf.open(path); pg = d[0]
    dr = pg.get_drawings()
    kinds = {}
    for q in dr:
        for it in q["items"]: kinds[it[0]] = kinds.get(it[0], 0) + 1
    pg.get_pixmap(dpi=60).save(path + ".png")
    return dict(drawings=len(dr), items=kinds, images=len(pg.get_images()))


CASES = {
    # name: (fill, three_d, renderers)
    "svg_show": ("svg", False, ["show"]),
    "svg_xps": ("svg", False, ["xps", "mspdf"]),
    "svg_3d": ("svg", True, ["normal", "export", "show"]),
    "png_3d": ("png", True, ["normal", "show"]),
    "tile_3d": ("tile", True, ["normal"]),
    "pattern": ("pattern", False, ["normal", "export"]),
    "linear": ("linear", False, ["normal", "export"]),
    "pathgrad": ("pathgrad", False, ["normal", "export"]),
    "pathgrad_3d": ("pathgrad", True, ["normal"]),
}


def run(lab, name):
    fill, three_d, rends = CASES[name]
    tb = textbox(lab, fill, three_d)
    rec = dict(case=name, fill=fill, three_d=three_d, xml=xml_flags(lab))
    for r in rends:
        tag = os.path.join(OUT, f"rend_{name}_{r}")
        try:
            if r == "normal": grab_normal(lab, tb, tag + ".png")
            elif r == "export": tb.Export(tag + ".png", 2)
            elif r == "show": grab_show(lab, tag + ".png")
            elif r == "xps":
                ok = print_to(lab, "Microsoft XPS Document Writer", tag + ".xps")
                rec["xps"] = xps_info(tag + ".xps") if ok else "no file"
            elif r == "mspdf":
                ok = print_to(lab, "Microsoft Print to PDF", tag + ".pdf")
                rec["mspdf"] = pdf_info(tag + ".pdf") if ok else "no file"
        except Exception as e:
            rec[r + "_error"] = repr(e)[:250]
    tb.Delete()
    return rec


if __name__ == "__main__":
    M.make_grid(GRID_SVG)
    names = sys.argv[1:] or list(CASES)
    lab = Lab(visible=True)
    lab.app.ActiveWindow.ViewType = 9
    res = []
    try:
        if not os.path.exists(GRID_PNG): M.grid_png(lab)
        for n in names:
            r = run(lab, n); res.append(r); print(json.dumps(r)[:900])
    finally:
        lab.close()
    json.dump(res, open("fill_renderers.json", "w"), indent=1)
