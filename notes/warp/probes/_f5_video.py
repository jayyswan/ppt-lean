"""Annotated screen recorder for the screen-snap probes.

Captures a screen region at FPS in a background thread and pipes frames to ffmpeg (imageio-ffmpeg, put on
sys.path by the caller). Each frame gets: the cursor (screenshots omit it), a ring while the left button
is down, and a 4x magnifier when the cursor is near the right screen edge.

Captions are kept apart from the footage when `raw=True`: the recorder then writes only the screen (no caption
band, no card frames) and, on stop(), a captions file `<out>.captions.json` with every say()/card()/speed
change stamped with its time in the raw video. f5_video_render.py draws the captions onto the raw video, so
they can be edited and re-rendered without recording again. With raw=False (the old behaviour) the caption
panel and cards are drawn into the video directly.
"""
import ctypes, json, textwrap, threading, time
import numpy as np
from PIL import Image, ImageDraw, ImageFont, ImageGrab

u = ctypes.windll.user32
SW = u.GetSystemMetrics(0)
F = "C:/Windows/Fonts/"
FONT_T = ImageFont.truetype(F + "arialbd.ttf", 30)
FONT_B = ImageFont.truetype(F + "arial.ttf", 24)
FONT_N = ImageFont.truetype(F + "consolab.ttf", 24)
FONT_S = ImageFont.truetype(F + "arial.ttf", 18)
CAP_H = 170
BAND_BG = (24, 28, 36)
CARD_BG = (20, 24, 32)


class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]


def cursor():
    p = POINT(); u.GetCursorPos(ctypes.byref(p)); return p.x, p.y


def draw_caption(img, title, text, note="", speed=1):
    """The caption panel, in the bottom CAP_H rows of img."""
    W, H = img.size
    d = ImageDraw.Draw(img)
    y0 = H - CAP_H
    d.rectangle((0, y0, W, H), fill=BAND_BG)
    d.rectangle((0, y0, W, y0 + 4), fill=(80, 160, 255))
    d.text((24, y0 + 14), title or "", font=FONT_T, fill=(255, 255, 255))
    yy = y0 + 56
    for line in textwrap.wrap(text or "", 118)[:3]:
        d.text((24, yy), line, font=FONT_B, fill=(215, 222, 235)); yy += 30
    if note:
        tw = d.textlength(note, font=FONT_N)
        d.rectangle((W - tw - 44, y0 + 14, W - 16, y0 + 48), fill=(30, 120, 60))
        d.text((W - tw - 30, y0 + 18), note, font=FONT_N, fill=(255, 255, 255))
    if speed and speed > 1:
        d.text((W - 90, H - 34), f">> x{speed}", font=FONT_S, fill=(255, 210, 90))
    return img


def card_image(W, H, title, body):
    img = Image.new("RGB", (W, H), CARD_BG); d = ImageDraw.Draw(img)
    d.text((80, 140), title, font=ImageFont.truetype(F + "arialbd.ttf", 44), fill=(255, 255, 255))
    yy = 230
    for para in body.split("\n"):
        for line in (textwrap.wrap(para, 90) or [""]):
            d.text((80, yy), line, font=ImageFont.truetype(F + "arial.ttf", 28), fill=(210, 218, 232)); yy += 40
        yy += 10
    return img


class Recorder:
    def __init__(self, path, region, fps=10, raw=False):
        import imageio_ffmpeg
        self.path, self.region, self.fps, self.raw = path, region, fps, raw
        self.W = region[2] - region[0]; self.H = region[3] - region[1] + (0 if raw else CAP_H)
        self.W += self.W % 2; self.H += self.H % 2
        self.w = imageio_ffmpeg.write_frames(path, (self.W, self.H), fps=fps, codec="libx264", quality=7,
                                             macro_block_size=2, output_params=[])
        self.w.send(None)
        self.title = ""; self.text = ""; self.note = ""; self.speed = 1; self.card_ = None; self.zoom_force = False
        self.lock = threading.Lock(); self.run = False; self.frames = 0
        self.masks = []          # screen rectangles painted over in every frame (e.g. the account avatar)
        self.events = []         # raw mode: caption timeline, in seconds of the raw video

    def _log(self, **e):
        e["t"] = round(self.frames / self.fps, 3); self.events.append(e)

    def say(self, title=None, text=None, note=""):
        with self.lock:
            if title is not None: self.title = title
            if text is not None: self.text = text
            self.note = note
            if self.raw: self._log(kind="say", title=self.title, text=self.text, note=self.note, speed=self.speed)

    def set_speed(self, n):
        with self.lock:
            self.speed = n
            if self.raw: self._log(kind="say", title=self.title, text=self.text, note=self.note, speed=n)

    def card(self, title, body, secs):
        if self.raw:
            with self.lock: self._log(kind="card", title=title, body=body, secs=secs)
            return                                   # the renderer inserts the card; no need to wait
        with self.lock: self.card_ = (title, body)
        time.sleep(secs)
        with self.lock: self.card_ = None

    def start(self):
        self.run = True; self.t = threading.Thread(target=self._loop, daemon=True); self.t.start()

    def stop(self):
        self.run = False; self.t.join(); self.w.close()
        if self.raw:
            json.dump(dict(fps=self.fps, size=[self.W, self.H], cap_h=CAP_H, events=self.events),
                      open(self.path.rsplit(".", 1)[0] + ".captions.json", "w", encoding="utf-8"),
                      indent=1, ensure_ascii=False)

    # --- rendering
    def _frame(self):
        with self.lock:
            card = self.card_
        if card: return card_image(self.W, self.H, *card)
        x0, y0, x1, y1 = self.region
        shot = ImageGrab.grab((x0, y0, x1, y1))
        img = Image.new("RGB", (self.W, self.H), (0, 0, 0)); img.paste(shot, (0, 0))
        d = ImageDraw.Draw(img)
        for (a, b, c, e) in self.masks: d.rectangle((a - x0, b - y0, c - x0, e - y0), fill=(32, 32, 32))
        cx, cy = cursor(); lx, ly = cx - x0, cy - y0
        down = u.GetAsyncKeyState(1) & 0x8000
        if down: d.ellipse((lx - 22, ly - 22, lx + 22, ly + 22), outline=(255, 60, 60), width=4)
        d.polygon([(lx, ly), (lx, ly + 26), (lx + 7, ly + 20), (lx + 12, ly + 31), (lx + 17, ly + 29), (lx + 12, ly + 18),
                   (lx + 21, ly + 18)], fill=(255, 255, 255), outline=(0, 0, 0))
        if cx >= SW - 70 or self.zoom_force:
            r = 40; box = (max(cx - r, x0), max(cy - r, y0), min(cx + r, SW), min(cy + r, y1))
            crop = ImageGrab.grab(box).resize(((box[2] - box[0]) * 4, (box[3] - box[1]) * 4), Image.NEAREST)
            cd = ImageDraw.Draw(crop)
            ex = (SW - 1 - box[0]) * 4
            cd.line((ex + 3, 0, ex + 3, crop.size[1]), fill=(255, 40, 40), width=2)
            kx, ky = (cx - box[0]) * 4, (cy - box[1]) * 4
            cd.line((kx - 14, ky, kx + 14, ky), fill=(255, 220, 0), width=2); cd.line((kx, ky - 14, kx, ky + 14), fill=(255, 220, 0), width=2)
            px_, py_ = 40, (y1 - y0) - crop.size[1] - 60
            img.paste(crop, (px_, py_))
            d.rectangle((px_ - 3, py_ - 3, px_ + crop.size[0] + 3, py_ + crop.size[1] + 3), outline=(255, 220, 0), width=3)
            d.rectangle((px_ - 3, py_ - 34, px_ + 12 + d.textlength("4x zoom at the cursor; red = screen edge", font=FONT_S), py_ - 3), fill=(0, 0, 0))
            d.text((px_ + 4, py_ - 30), "4x zoom at the cursor; red = screen edge", font=FONT_S, fill=(255, 220, 0))
        if not self.raw:
            with self.lock:
                draw_caption(img, self.title, self.text, self.note, self.speed)
        return img

    def _loop(self):
        t_prev = time.perf_counter(); vt = 0.0
        while self.run:
            img = self._frame()
            now = time.perf_counter(); vt += (now - t_prev) / max(self.speed, 1); t_prev = now
            due = int(vt * self.fps) - self.frames
            if due > 0:
                b = img.tobytes()
                for _ in range(min(due, 30)): self.w.send(b); self.frames += 1
            time.sleep(max(0.0, 1 / self.fps - (time.perf_counter() - now)))
