"""Render a captioned video from a raw screen recording and its captions file (see _f5_video.Recorder, raw mode).

The captions file is plain JSON and is meant to be edited by hand:
  {"fps": 6, "size": [W, H], "cap_h": 170,
   "events": [{"t": 0.0, "kind": "card", "title": "...", "body": "...", "secs": 12},
              {"t": 0.0, "kind": "say", "title": "...", "text": "...", "note": "...", "speed": 1}, ...]}
t is the time in the raw video (seconds). A "say" event sets the caption panel from t on; a "card" event inserts
a full-frame text card of `secs` seconds at t (the raw video pauses meanwhile). `speed` only shows the ">> xN"
marker: fast-forwarding happened at recording time.

Usage: py f5_video_render.py <imageio-ffmpeg dir> <raw.mp4> <captions.json> <out.mp4>
"""
import json, sys
sys.path.insert(0, sys.argv[1])
import imageio_ffmpeg
from PIL import Image
from _f5_video import draw_caption, card_image

raw_path, cap_path, out_path = sys.argv[2:5]
cap = json.load(open(cap_path, encoding="utf-8"))
ev = sorted(cap["events"], key=lambda e: e["t"])              # stable: cards before says at the same t
rd = imageio_ffmpeg.read_frames(raw_path); meta = next(rd)
W, H = meta["size"]; fps = cap.get("fps") or meta["fps"]; ch = cap.get("cap_h", 170)
OW, OH = W, H + ch
wr = imageio_ffmpeg.write_frames(out_path, (OW, OH), fps=fps, codec="libx264", quality=7, macro_block_size=2,
                                 output_params=[])
wr.send(None)
state = dict(title="", text="", note="", speed=1); j = 0; n = 0; nc = 0
for i, fr in enumerate(rd):
    t = i / fps
    while j < len(ev) and ev[j]["t"] <= t + 1e-9:
        e = ev[j]; j += 1
        if e["kind"] == "card":
            img = card_image(OW, OH, e["title"], e["body"]).tobytes()
            for _ in range(int(round(e["secs"] * fps))): wr.send(img); nc += 1
        else:
            state = dict(title=e.get("title", ""), text=e.get("text", ""), note=e.get("note", ""),
                         speed=e.get("speed", 1))
    img = Image.new("RGB", (OW, OH)); img.paste(Image.frombytes("RGB", (W, H), fr), (0, 0))
    draw_caption(img, **state)
    wr.send(img.tobytes()); n += 1
for e in ev[j:]:                                               # cards after the last frame
    if e["kind"] == "card":
        img = card_image(OW, OH, e["title"], e["body"]).tobytes()
        for _ in range(int(round(e["secs"] * fps))): wr.send(img); nc += 1
wr.close()
print(f"{out_path}: {n} screen frames + {nc} card frames at {fps} fps = {(n + nc) / fps:.1f} s")
