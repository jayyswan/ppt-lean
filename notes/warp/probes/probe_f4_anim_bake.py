"""Batch 2, F4: can an animation's end state (custom curved motion path + Spin 360, With Previous) be
baked into a shape?

Routes:
 1. Duplicate slide (+ Morph transition): where is the duplicate's triangle? (start or end state)
 2. Slide show: at the end of the animation press Ctrl+C; list clipboard formats; paste in normal view.
 3. Normal view: click where the motion path's end ghost is drawn; what gets selected?
 4. Select the motion path itself and Ctrl+C / Ctrl+V: what is pasted?
 (5. Video/GIF export: raster by format; not run.)

Usage: py probe_f4_anim_bake.py -> f4_anim_bake.json. Takes the screen and keyboard.
"""
import ctypes, json, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
import win32clipboard as wcb
from pywinauto import Desktop, mouse, keyboard
from warplab import Lab

u = ctypes.windll.user32
lab = Lab(visible=True)
out = {}


def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)


def clip_formats():
    fm = []
    try:
        wcb.OpenClipboard(); f = 0
        while True:
            f = wcb.EnumClipboardFormats(f)
            if not f: break
            try: fm.append(wcb.GetClipboardFormatName(f))
            except Exception: fm.append(str(f))
    finally:
        try: wcb.CloseClipboard()
        except Exception: pass
    return fm


def clear_clip():
    try: wcb.OpenClipboard(); wcb.EmptyClipboard()
    finally: wcb.CloseClipboard()


def state(sh):
    return dict(left=round(sh.Left, 3), top=round(sh.Top, 3), w=round(sh.Width, 3), h=round(sh.Height, 3),
                rot=round(sh.Rotation, 3))


PATH = "M 0 0 C 0.15 -0.25 0.35 0.25 0.45 0.05 E"     # relative to slide size

try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3
    uiwin().set_focus(); time.sleep(1); win.ViewType = 9; win.View.ZoomToFit = True; time.sleep(0.6)
    px = lambda v: win.PointsToScreenPixelsX(v); py = lambda v: win.PointsToScreenPixelsY(v)
    s = lab.s
    tri = s.Shapes.AddShape(8, 80, 220, 90, 70)       # msoShapeRightTriangle
    tri.Name = "TRI"
    seq = s.TimeLine.MainSequence
    mp = seq.AddEffect(tri, 127, 0, 1)                 # msoAnimEffectPathDown (a motion path), On Click
    mp.Behaviors(1).MotionEffect.Path = PATH
    mp.Timing.Duration = 1.0
    sp = seq.AddEffect(tri, 15, 0, 2)                  # msoAnimEffectSpin, With Previous
    sp.Timing.Duration = 1.0
    out["effects"] = [(e.EffectType, e.Timing.TriggerType) for e in seq]
    out["path_read"] = mp.Behaviors(1).MotionEffect.Path
    out["start_state"] = state(tri)
    # predicted end position of the triangle's centre (relative path, slide 960x540)
    out["predicted_end_centre"] = (tri.Left + tri.Width / 2 + 0.45 * 960, tri.Top + tri.Height / 2 + 0.05 * 540)

    # 1. duplicate slide + Morph
    dup = s.Duplicate()(1)
    try:
        dup.SlideShowTransition.EntryEffect = 3953    # ppEffectMorphByObject
        morph = True
    except Exception as e:
        morph = repr(e)[:120]
    out["route1_duplicate"] = dict(morph_set=morph, dup_state=state(dup.Shapes("TRI")),
                                   dup_effects=dup.TimeLine.MainSequence.Count)
    dup.Delete()
    print("route1", out["route1_duplicate"])

    # 2. slide show, Ctrl+C at the end
    clear_clip()
    ss = lab.p.SlideShowSettings; ss.StartingSlide = 1; ss.EndingSlide = 1
    ssw = ss.Run(); time.sleep(2.0)
    ssw.View.Next(); time.sleep(2.5)                    # play the click animation
    keyboard.send_keys("^c"); time.sleep(0.8)
    out["route2_slideshow"] = dict(clipboard_after_ctrl_c=clip_formats(),
                                   com_state_during_show=state(ssw.View.Slide.Shapes("TRI")))
    try:
        r = ssw.View.Slide.Shapes("TRI")
        out["route2_slideshow"]["com_left_top_during_show"] = (r.Left, r.Top)
    except Exception as e:
        out["route2_slideshow"]["err"] = repr(e)[:100]
    # right-click menu in slide show: list items
    try:
        mouse.right_click(coords=(u.GetSystemMetrics(0) // 2, u.GetSystemMetrics(1) // 2)); time.sleep(1.0)
        items = [c.window_text() for d in Desktop(backend="uia").windows()
                 for c in d.descendants(control_type="MenuItem")]
        out["route2_slideshow"]["context_menu"] = items[:40]
        keyboard.send_keys("{ESC}"); time.sleep(0.5)
    except Exception as e:
        out["route2_slideshow"]["menu_err"] = repr(e)[:100]
    ssw.View.Exit(); time.sleep(1.5)
    print("route2", out["route2_slideshow"])

    win.Activate(); uiwin().set_focus(); time.sleep(0.8); win.ViewType = 9; time.sleep(0.5)
    n_before = s.Shapes.Count
    # 3. click on the end ghost (shown while the motion path is selected)
    tri.Select(); time.sleep(0.5)
    ex, ey = out["predicted_end_centre"]
    # select the motion path by clicking on its midpoint-ish (on the drawn path)
    mouse.click(coords=(int(px(ex)), int(py(ey)))); time.sleep(0.8)
    sel = lab.app.ActiveWindow.Selection
    r3 = dict(selection_type=sel.Type)
    try: r3["selected_shapes"] = [sel.ShapeRange(i).Name for i in range(1, sel.ShapeRange.Count + 1)]
    except Exception: pass
    out["route3_ghost_click"] = r3
    print("route3", r3)

    # 4. Ctrl+C / Ctrl+V with whatever is selected after clicking on the path start (path selected)
    clear_clip()
    keyboard.send_keys("^c"); time.sleep(0.8)
    fm = clip_formats()
    keyboard.send_keys("^v"); time.sleep(1.2)
    out["route4_copy_path"] = dict(clipboard=fm, shapes_before=n_before, shapes_after=s.Shapes.Count,
                                   new=[(s.Shapes(i).Name, s.Shapes(i).Type, state(s.Shapes(i)))
                                        for i in range(n_before + 1, s.Shapes.Count + 1)],
                                   effects_after=s.TimeLine.MainSequence.Count)
    print("route4", out["route4_copy_path"])
    out["route5_video_gif"] = "not run: output is a video/GIF file (raster by format)"
finally:
    json.dump(out, open("f4_anim_bake.json", "w"), indent=1, default=str)
    try: lab.close()
    except Exception as e: print("close", e)
