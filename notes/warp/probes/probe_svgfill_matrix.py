"""Probe 41b: which settings make a text *picture fill* follow the text warp?

The fill is a diagnostic grid (straight lines), so a warped fill shows bent lines. Each variant
sets one thing on top of a warped Full Block with a picture fill, then records three renders:
the live screen (DPI-aware grab of the slide area), Shape.Export PNG, and the EMF from Paste
Special (dissected: a warped fill would need the fill as warped vector paths or a bitmap,
an affine DrawImagePoints of a nested metafile means "not warped").

Usage: py probe_svgfill_matrix.py [VARIANT ...]  -> svgfill_matrix.json, PNGs in %TEMP%\\svgfill
Takes the screen (brings PowerPoint to the foreground).
"""
import ctypes, json, os, sys, tempfile, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import win32gui, win32con
from PIL import ImageGrab
from warplab import Lab, WARP_ID
import probe_svgfill as P
from emfparse import dissect, summary

OUT = P.OUT
GRID = os.path.join(OUT, "grid.svg")


def make_grid(path, n=8, w=400, h=400):
    lines = "".join(f'<path d="M{w*i/n:.1f} 0V{h}" />' for i in range(n + 1)) + \
            "".join(f'<path d="M0 {h*i/n:.1f}H{w}" />' for i in range(n + 1))
    open(path, "w").write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" '
                          f'width="{w}" height="{h}"><g stroke="#000" stroke-width="6" '
                          f'fill="none">{lines}</g></svg>')


def grid_png(lab):
    """PNG of the same grid, made in PowerPoint (lines -> Export)."""
    p = os.path.join(OUT, "grid.png")
    if os.path.exists(p): return p
    names = []
    for i in range(9):
        a = lab.s.Shapes.AddLine(50 * i, 0, 50 * i, 400); a.Line.Weight = 6; names.append(a.Name)
        b = lab.s.Shapes.AddLine(0, 50 * i, 400, 50 * i); b.Line.Weight = 6; names.append(b.Name)
    g = lab.s.Shapes.Range(names).Group(); g.Export(p, 2); g.Delete()
    return p


def screen_grab(lab, tb, path):
    hwnd = win32gui.FindWindow("PPTFrameClass", None)
    win32gui.ShowWindow(hwnd, win32con.SW_MAXIMIZE)
    try: win32gui.SetForegroundWindow(hwnd)
    except Exception: pass
    w = lab.app.ActiveWindow
    w.Selection.Unselect()
    time.sleep(1.5)
    x0 = w.PointsToScreenPixelsX(tb.Left - 20); y0 = w.PointsToScreenPixelsY(tb.Top - 20)
    x1 = w.PointsToScreenPixelsX(tb.Left + tb.Width + 20)
    y1 = w.PointsToScreenPixelsY(tb.Top + tb.Height + 20)
    ImageGrab.grab((x0, y0, x1, y1), all_screens=True).save(path)


def apply(tb, what):
    f2 = tb.TextFrame2.TextRange.Font
    if what == "tile": f2.Fill.TextureTile = -1
    elif what == "shadow": f2.Shadow.Visible = -1; f2.Shadow.OffsetX = 4; f2.Shadow.OffsetY = 4
    elif what == "glow": f2.Glow.Radius = 6; f2.Glow.Color.RGB = 0x00FFFF
    elif what == "softedge": f2.SoftEdgeFormat = 1
    elif what == "reflection": f2.Reflection.Type = 1
    elif what == "bevel": tb.TextFrame2.ThreeD.BevelTopType = 3
    elif what == "rot3d": tb.TextFrame2.ThreeD.SetPresetCamera(9)   # a perspective camera
    elif what == "transp": f2.Fill.Transparency = 0.2
    elif what == "outline": f2.Line.Visible = -1; f2.Line.Weight = 1; f2.Line.ForeColor.RGB = 0xFF
    elif what == "gradient":
        f2.Fill.TwoColorGradient(1, 1)       # horizontal stripes of colour: bends if warped
    elif what == "nowarp": tb.TextFrame2.WarpFormat = 36
    elif what == "base": pass
    else: raise KeyError(what)


VARIANTS = ["base", "tile", "shadow", "glow", "softedge", "reflection", "bevel", "rot3d",
            "transp", "outline", "gradient", "png:base", "png:tile", "png:shadow", "png:bevel"]


def run(lab, name, warp="textInflate"):
    src, what = (name.split(":") + [None])[:2] if ":" in name else ("svg", name)
    pic_path = grid_png(lab) if src == "png" else GRID
    tb = lab.textbox("█", size=200, box=(80, 60, 560, 320)); tb.Name = "TXT"
    rec = dict(variant=name, warp=warp)
    try:
        P.fill_text(tb, pic_path)
        tb.TextFrame2.WarpFormat = WARP_ID[warp]
        apply(tb, what)
        tag = f"mx_{name.replace(':', '_')}_{warp}"
        screen_grab(lab, tb, os.path.join(OUT, tag + "_screen.png"))
        tb.Export(os.path.join(OUT, tag + "_export.png"), 2)
        pic, rec["emf"] = P.emf_paste(lab, tb, tag)
        d = rec["emf"].get("dissect", {})
        rec["verdict_emf"] = ("raster" if d.get("bitmaps") and "Texture" not in str(d.get("objects"))
                              else "affine-metafile" if d.get("nested_metafiles") else "other")
        pic.Delete()
    except Exception as e:
        rec["error"] = repr(e)[:300]
    tb.Delete()
    return rec


if __name__ == "__main__":
    make_grid(GRID)
    names = sys.argv[1:] or VARIANTS
    lab = Lab(visible=True)
    lab.app.ActiveWindow.ViewType = 9       # normal view
    res = []
    try:
        for n in names:
            r = run(lab, n); res.append(r)
            print(n, r.get("error") or r.get("verdict_emf"),
                  r.get("emf", {}).get("dissect", {}).get("objects"))
    finally:
        lab.close()
    json.dump(res, open("svgfill_matrix.json", "w"), indent=1)
