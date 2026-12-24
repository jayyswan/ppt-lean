"""Try the extraction step (_f5_extract.py) on the saved final slide of a full run, without re-running it.

Usage: py dev_f5_extract.py <run json>   (its slide_copy holds the final bake, the live chart and slide 2)
-> <run>_extract_dev.json
"""
import json, sys, time
from fractions import Fraction
import _f5_nt as N, _f5_lock as H
from _f5_extract import extract
import _f5_extract
_f5_extract.DEBUG = r'C:/Users/jason/AppData/Local/Temp/claude/s/740286652588/scratchpad'

N.FAST = True
RUN = sys.argv[1]; d = json.load(open(RUN)); OUT = RUN.replace(".json", "_extract_dev.json")
out = {}
save = lambda: json.dump(out, open(OUT, "w"), indent=1, default=str)


def label(S, text, align="r", size=12):
    tf = S.TextFrame; tf.AutoSize = 0; tf.WordWrap = -1
    tf.MarginLeft = tf.MarginRight = 4; tf.MarginTop = tf.MarginBottom = 0; tf.VerticalAnchor = 3
    tr = tf.TextRange; tr.Text = text; tr.Font.Size = size; tr.Font.Bold = -1; tr.Font.Color.RGB = 0xFFFFFF
    tr.ParagraphFormat.Alignment = {"l": 1, "c": 2, "r": 3}[align]


lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
try:
    lab.p.Slides.InsertFromFile(d["slide_copy"], 0, 1, 2)
    lab.p.Slides(3).Delete(); lab.s = s1 = lab.p.Slides(1); s2 = lab.p.Slides(2)
    win.ViewType = 1; win.View.Zoom = 100; win.View.GotoSlide(1); time.sleep(1)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    px, py = N.pxf(win)
    parts = [z for z in s1.Shapes if z.Name.startswith("P")]
    live = next(z for z in s1.Shapes if z.Type == 7)
    vmax = float(sys.argv[2]) if len(sys.argv) > 2 else 250.0
    rec = extract(lab, s1, s2, px, py, parts, live, hi=d["axis_t"][1],
                  alpha=Fraction(d["alpha"]).limit_denominator(1000), beta=Fraction(d["beta"]).limit_denominator(1000),
                  vmax=vmax, b=d["squares"]["b"], U=d["squares"]["unit"], out=out, save=save, label=label,
                  tmp=lab.tmp)
    print({k: v for k, v in rec.items() if k != "curve_su"})
    from PIL import ImageGrab
    ImageGrab.grab((int(px(s1.Shapes("trendline").Left - 120)), int(py(40)), int(px(s1.Shapes("trendline").Left + 330)), int(py(480)))).save(
        _f5_extract.DEBUG + "/extract_result.png")
finally:
    save()
    time.sleep(2)
    try: lab.close()
    except Exception as e: print("close", e)
