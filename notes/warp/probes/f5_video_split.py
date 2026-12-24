"""Split an already-captioned recording (old _f5_video.Recorder output) into raw footage + an editable captions file.

Screen frames keep their top part (the caption band, the bottom CAP_H rows, is cut off); card frames are
dropped and logged as card events. The caption timeline is recovered from the band: a new segment starts where
the band changes, and each segment's title and note are identified by rendering every candidate (the titles the
probe could show, the notes built from the run's JSON) in the same font and taking the closest match. Each
segment's text is then written in the current wording (CAPTIONS below), so the old captions are replaced, not
copied. Edit the captions file and run f5_video_render.py to get the final video.

Usage: py f5_video_split.py <imageio-ffmpeg dir> <captioned.mp4> <run.json> <raw.mp4>
       -> <raw>.mp4 and <raw>.captions.json
"""
import json, sys
sys.path.insert(0, sys.argv[1])
from fractions import Fraction
import imageio_ffmpeg
import numpy as np
from PIL import Image
from _f5_video import draw_caption, CAP_H

src, run_path, raw_path = sys.argv[2:5]
d = json.load(open(run_path))
cl = d["clamps"]

# --- candidate titles and notes the old recording could show
fixed = ["1 · Setup: the edge rectangle", "Input: the coefficient squares (slide 2)",
         "1 · Setup: the chart and seven data points", "1 · Setup: chart options (menu picks, applied by script)",
         "2 · Calibration: bake", "2 · Calibration: rectangle G", "2 · Calibration: slide G to R",
         "2 · Calibration: rectangle C", "2 · Calibration: rectangle M", "3 · The seven values", "4 · Read the sextic", ""]
steps = lambda pre, cat: [pre + s for s in (": make room", ": place the helper", ": snap the chart",
                                             ": push the border to the edge", f": drag bar {cat} off the chart")]
titles = fixed + steps("2 · Calibration", 1) + sum((steps(f"3 · Value {k} of 7", k) for k in range(1, 8)), [])
notes = ["", f"R at screen px {d['edge']['px']}", f"m = {d['cal']['m']:.2f} pt   c = {d['cal']['c']:.2f} pt"]
notes += [f"D = {c['D']:.2f} pt" for c in cl] + [f"stored {c['stored']}" for c in cl]
notes = list(dict.fromkeys(notes))

# --- current wording, keyed by title
al = Fraction(d["alpha"]).limit_denominator(1000); be = Fraction(d["beta"]).limit_denominator(1000)
CAPTIONS = {
 "1 · Setup: the edge rectangle": "Snap To Shapes on, Snap To Grid off; the window runs past the right screen edge. "
    "Draw a narrow rectangle and drag its right side handle far past the screen edge: it stops at the edge. That "
    "side, R, is the fixed reference for every length.",
 "Input: the coefficient squares (slide 2)": "A unit square and seven squares of side |b0| ... |b6|, blue for +, red "
    "for -: b = √2/2, -π/3, √3/2, 2^(1/3), -e/2, -(1+√5)/4, (ln 5)/2. They are the coefficients of P(s) = Σ b_i s^i, "
    "with s = (x - 4)/3 running over [-1, 1] across the seven categories.",
 "1 · Setup: the chart and seven data points": "Insert > Object > Microsoft Graph Chart (sample data). In the "
    "datasheet: select East's 1st-3rd Qtr, Copy, click the first empty column, Paste. East now has 7 values, and "
    "nothing was typed.",
 "1 · Setup: chart options (menu picks, applied by script)": "Chart Type: Bar. Legend on; Format Chart Area > Font: "
    "Auto scale off, so the legend stays 92 pt wide. Tick labels: None. Value axis Scale: untick Auto, so it stays "
    "at 0 to 100.",
 "2 · Calibration: bake": "Copy the chart, Paste Special > Picture (Enhanced Metafile), Ungroup (applied by script). "
    "The bake is at slide scale and its bars are not clipped, so c and m can be caught on its edges.",
 "2 · Calibration: rectangle G": "Hide the live chart (Selection Pane eye). Make rectangle G and drag its side "
    "handles until its left side snaps onto the axis and its right side onto the last gridline: |G| = plot width.",
 "2 · Calibration: slide G to R": "Drag G until its right side snaps onto R. The gap between the helper's left side "
    "and G is now D_cal - plot width = D_cal - (D_cal - c) = c, whatever D_cal was.",
 "2 · Calibration: rectangle C": "Make rectangle C: left side snapped onto the helper's left side, right side onto "
    "G's left side. |C| = c.",
 "2 · Calibration: rectangle M": "Make rectangle M: left side snapped onto the last gridline, right side onto the "
    "clamped bar's end. |M| = m, the clamp's overshoot past the plot.",
 "3 · The seven values": f"Tick and untick Auto on the value axis (it refreezes at 0 to 150). For each k: helper "
    f"width D_k = |C| + |M|/u_k with u_k = α P((k-4)/3) + β, α = {al}, β = {be} (shortcut shapes), then the same "
    f"four moves. Graph stores hi x (1 + u_k).",
 "4 · Read the sextic": "Tick Auto on the value axis, Chart Type: Column, Add Trendline > Polynomial, order 6, on "
    "East (applied by script). The trendline is hi(1 + β + α P((x - 4)/3)): P itself, stretched and shifted by known "
    "amounts.",
 "": "",
}
SNAP = (" Drag the helper right until its right side snaps onto the edge rectangle's side R: its left side, where "
        "the chart will go, is then exactly D from the screen edge.")


def text_for(title):
    if title in CAPTIONS: return CAPTIONS[title]
    pre, step = title.split(": ", 1)
    cal = pre.startswith("2")
    k = None if cal else int(pre.split()[3])
    if step == "make room": return "Open the chart in place and drag its border in, so the chart can be moved."
    if step == "place the helper":
        if cal:
            return ("Calibration helper: width D_cal = 7 unit squares. Any width from 360 to 700 pt would do: this "
                    "clamp is only a sample to measure c and m from, and D_cal cancels out of c." + SNAP)
        return (f"Helper {k}: width D{k} = |C| + |M|/u{k}, made from rectangles C and M and the squares, so that "
                f"Graph stores hi x (1 + u{k})." + SNAP)
    if step == "snap the chart":
        return ("Drag the chart until its left side snaps onto the helper's left side. A miss of a few pixels doesn't "
                "matter: the snap corrects it.")
    if step == "push the border to the edge":
        return ("Double-click the chart and drag the hatched border's right handle far past the screen edge. It stops "
                "at the edge, so the chart's width is now set by D alone.")
    if step.startswith("drag bar"):
        return ("Click the bar, click it again, click its end; drag far right and release anywhere past the chart. "
                "Graph stores a fixed clamp value: hi x (1 + m/(D - c)).")
    raise KeyError(title)


def note_for(note):
    if note.startswith("stored "): return f"Graph stored {float(note[7:]):.1f}"
    return note


# --- pass over the video
rd = imageio_ffmpeg.read_frames(src); meta = next(rd)
W, Hf = meta["size"]; fps = meta["fps"]; H = Hf - CAP_H
wr = imageio_ffmpeg.write_frames(raw_path, (W, H), fps=fps, codec="libx264", quality=8, macro_block_size=2,
                                 output_params=[])
wr.send(None)
segs, cards = [], []                 # segs: [raw_t, band]; cards: [raw_t, n_frames]
prev = None; n_raw = 0; in_card = False
for fr in rd:
    a = np.frombuffer(fr, np.uint8).reshape(Hf, W, 3)
    line = a[H + 2, :, :].astype(int).mean(0)
    is_card = not (line[2] > 150 and line[0] < 140)          # the band's blue top rule is missing on cards
    if is_card:
        if not in_card: cards.append([n_raw / fps, 0])
        cards[-1][1] += 1; in_card = True; continue
    in_card = False
    band = a[H:, :, :]
    small = band[::3, ::3].astype(np.int16)
    if prev is None or np.abs(small - prev).mean() > 2.0:
        segs.append([n_raw / fps, band.copy()]); prev = small
    wr.send(np.ascontiguousarray(a[:H]).tobytes()); n_raw += 1
wr.close()

# --- identify each segment: closest rendered (title, note) over the band's top rows; speed marker by colour
def render(title, note):
    img = Image.new("RGB", (W, CAP_H)); draw_caption(img, title, "", note, 1)
    return np.asarray(img)[8:54:2, ::2].astype(np.int16)

R_t = {t: render(t, "") for t in titles}
events, prev_key = [], None
for t0, band in segs:
    top = band[8:54:2, ::2].astype(np.int16)
    tl = min(titles, key=lambda t: np.abs(R_t[t][:, :450] - top[:, :450]).mean())   # left part: title only
    nt = min(notes, key=lambda n: np.abs(render(tl, n) - top).mean())
    corner = band[CAP_H - 36:CAP_H - 10, W - 95:W - 10].astype(int)
    yellow = ((corner[..., 0] > 200) & (corner[..., 1] > 170) & (corner[..., 2] < 140)).sum()
    sp = 3 if yellow > 20 else 1
    key = (tl, nt, sp)
    if key == prev_key: continue
    prev_key = key
    events.append(dict(t=round(t0, 3), kind="say", title=tl, text=text_for(tl), note=note_for(nt), speed=sp))

# --- cards: the intro and the result card, in the current wording
intro = ("PowerPoint + Microsoft Graph. Seven squares whose sides are the coefficients b0..b6 of a sextic P(s) become "
         "seven data values, and Graph's order-6 trendline then draws P, stretched and shifted by known rational "
         "amounts.\nNothing is typed and no press has to hit an exact pixel: every length enters by a snap or by a "
         "resize that stops at the screen edge.\nMouse actions are real. Menu picks and checkboxes are applied by "
         "script and named in the captions. Shapes whose size is a constructible combination of lengths already on "
         "the slide are created by script (the agreed shortcut); the mouse places every one of them.")
ro = d["readoff"]; tS, T = d["stored_t"], d["targets"]
result = ("Stored values, mapped back, against the squares' sextic P((k - 4)/3):\n" + "\n".join(
    f"k = {k + 1}:  {tS[k]:.4f}  vs  {T[k]:.4f}   (error {tS[k] - T[k]:+.4f})" for k in range(7)) +
    f"\nBaked trendline vs P(s): max {ro['max_dev_vs_target']:.3f}, rms {ro['rms_dev_vs_target']:.4f}, on a range "
    f"of {ro['target_range']:.2f}. Graph rounds stored values to 0.1, which allows about ±0.002.")
cev = []
for i, (t0, n) in enumerate(cards):
    first, last = i == 0 and t0 == 0, i == len(cards) - 1 and t0 >= n_raw / fps - 1e-6
    title, body = ("Seven squares in, their sextic out", intro) if first else ("Result", result) if last else \
                  (f"Card {i + 1}", "")
    cev.append(dict(t=round(t0, 3), kind="card", title=title, body=body, secs=round(n / fps, 2)))
cap = dict(fps=fps, size=[W, H], cap_h=CAP_H, events=cev + events)
json.dump(cap, open(raw_path.rsplit(".", 1)[0] + ".captions.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
print(f"raw: {n_raw} frames ({n_raw / fps:.1f} s); {len(events)} caption segments; cards: {[(c['title'], c['secs']) for c in cev]}")
for e in events: print(f"{e['t']:7.2f}  x{e['speed']}  {e['title']}  |  {e['note']}")
