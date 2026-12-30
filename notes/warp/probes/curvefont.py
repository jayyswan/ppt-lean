"""curvefont: build a one-glyph CFF (cubic) font whose glyph carries a given curve exactly.

The glyph for 'A' (and U+E000) is the region between an open cubic-Bezier curve and a straight
line below it, so the curve is literally part of the glyph boundary; a text warp of that glyph
therefore contains the warped curve. Also: session-only install (AddFontResourceW +
WM_FONTCHANGE), undone by `uninstall`. Nothing is written to the registry or the Fonts folder.

  py curvefont.py build OUT.otf        build from CURVE (font units, y up)
  py curvefont.py install OUT.otf | uninstall OUT.otf
"""
import ctypes, sys
from fontTools.fontBuilder import FontBuilder
from fontTools.pens.t2CharStringPen import T2CharStringPen

FAMILY = "PptcCurve"
UPM = 1000
# S curve as cubic Bezier pieces (font units, y up): start, then (c1, c2, end) triples
CURVE = [(50, 500), [(150, 900), (250, 100), (350, 500)], [(450, 900), (550, 100), (650, 500)]]
FLOOR = -100      # straight bottom edge of the region (below the baseline, inside descent)


def split(curve, k):
    """Split every cubic piece into k equal-parameter pieces (de Casteljau): same curve,
    more on-curve nodes, so PowerPoint's per-piece warp approximation has less to cover."""
    if k <= 1: return curve
    out = [curve[0]]; p0 = curve[0]
    lerp = lambda a, b, t: (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t)
    for c1, c2, p3 in curve[1:]:
        seg = (p0, c1, c2, p3)
        for j in range(k, 1, -1):
            t = 1.0 / j
            a, b, c, d = seg
            ab, bc, cd = lerp(a, b, t), lerp(b, c, t), lerp(c, d, t)
            abc, bcd = lerp(ab, bc, t), lerp(bc, cd, t)
            m = lerp(abc, bcd, t)
            out.append([ab, abc, m]); seg = (m, bcd, cd, d)
        out.append([seg[1], seg[2], seg[3]]); p0 = p3
    return out


def glyph_under(curve, floor, width):
    pen = T2CharStringPen(width, None)
    x0, y0 = curve[0]
    pen.moveTo((x0, floor))
    pen.lineTo((x0, y0))
    for c1, c2, p in curve[1:]:
        pen.curveTo(c1, c2, p)
    pen.lineTo((curve[-1][-1][0], floor))
    pen.closePath()
    return pen.getCharString()


def build(path, curve=CURVE, floor=FLOOR, k=1, family=None):
    global FAMILY
    if family: FAMILY = family
    curve = split(curve, k)
    width = curve[-1][-1][0] + 50
    fb = FontBuilder(UPM, isTTF=False)
    names = [".notdef", "space", "A"]
    fb.setupGlyphOrder(names)
    fb.setupCharacterMap({0x20: "space", 0x41: "A", 0xE000: "A"})
    empty = T2CharStringPen(500, None); empty.moveTo((0, 0)); empty.lineTo((0, 1)); empty.closePath()
    sp = T2CharStringPen(300, None)
    cs = {".notdef": T2CharStringPen(500, None).getCharString(), "space": sp.getCharString(),
          "A": glyph_under(curve, floor, width)}
    fb.setupCFF(FAMILY, {"FullName": FAMILY}, cs, {})
    fb.setupHorizontalMetrics({".notdef": (500, 0), "space": (300, 0), "A": (width, 0)})
    fb.setupHorizontalHeader(ascent=1000, descent=-300)
    fb.setupNameTable({"familyName": FAMILY, "styleName": "Regular", "uniqueFontIdentifier": FAMILY + "-1",
                       "fullName": FAMILY, "psName": FAMILY, "version": "Version 1.0"})
    fb.setupOS2(sTypoAscender=1000, sTypoDescender=-300, usWinAscent=1000, usWinDescent=300,
               achVendID="PPTC", fsType=0)
    fb.setupPost()
    fb.save(path)


def _broadcast():
    ctypes.windll.user32.SendMessageTimeoutW(0xFFFF, 0x001D, 0, 0, 0x0002, 2000, None)


def install(path):
    n = ctypes.windll.gdi32.AddFontResourceW(path); _broadcast(); return n


def uninstall(path):
    n = ctypes.windll.gdi32.RemoveFontResourceW(path); _broadcast(); return n


if __name__ == "__main__":
    cmd, path = sys.argv[1], sys.argv[2]
    print({"build": build, "install": install, "uninstall": uninstall}[cmd](path))
