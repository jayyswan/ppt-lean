"""Does dragging a side handle of a rectangle snap exactly to another shape's edge (Snap To Shapes on, grid off)?

Needed to capture the calibration segments c and m from a bake by mouse: a rectangle whose sides are dragged
onto a baked gridline, a baked bar end, the chart's left side and the edge rectangle's right side.
Targets: synthetic (a rectangle side, a line, at non-pixel positions) and real baked chart parts (the last
vertical gridline and the East bar ends of a default bar chart). Takes the mouse inside its PowerPoint window.

Usage: py probe_f5_nt_resizesnap.py -> f5_nt_resizesnap.json
"""
import ctypes, json, random, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import _f5_nt as N, _f5_lock as H

N.FAST = True
random.seed(3)
out = dict(tests=[])
def save(): json.dump(out, open("f5_nt_resizesnap.json", "w"), indent=1, default=str)

lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
try:
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    px, py = N.pxf(win)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    s = lab.s

    def resize(S, side, x_target, label):
        """Drag S's left/right middle handle to near x_target; report where that side ended up."""
        res = []
        for attempt in range(4):
            H.focus(); S.Select(); time.sleep(0.3)
            xe = S.Left if side == "L" else S.Left + S.Width
            yh = py(S.Top + S.Height / 2)
            miss = random.choice([-3, -2, 2, 3])
            N.drag(px(xe), yh, px(x_target) + miss, yh, dwell=0.5)
            got = S.Left if side == "L" else S.Left + S.Width
            res.append(dict(miss=miss, got=got, err=got - x_target, top=S.Top, h=S.Height))
            H.esc()
            if abs(got - x_target) < 1e-3: break
        rec = dict(label=label, side=side, target=x_target, tries=res, ok=abs(res[-1]["err"]) < 1e-3)
        out["tests"].append(rec); save(); print(rec, flush=True)
        return rec

    # synthetic targets at non-pixel positions
    t1 = s.Shapes.AddShape(1, 300.37, 60, 50, 30)
    ln = s.Shapes.AddLine(520.61, 40, 520.61, 120)
    t2 = s.Shapes.AddShape(1, 590.0, 100, 50.23, 30)            # right side at 640.23
    S = s.Shapes.AddShape(1, 330, 200, 120, 30); S.Fill.ForeColor.RGB = 0xC08000
    resize(S, "L", 300.37, "rect left side (far below)")
    resize(S, "R", 520.61, "line")
    resize(S, "R", 640.23, "rect right side")
    S2 = s.Shapes.AddShape(1, 330, 92, 120, 20)                   # directly under t1
    resize(S2, "L", 300.37, "rect left side (adjacent)")
    for x in (t1, ln, t2, S, S2): x.Delete()

    # a real bake: default chart as horizontal bars, pasted as picture and ungrouped
    sh = s.Shapes.AddOLEObject(Left=120, Top=60, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; ch.ChartType = 57
    H.refresh(sh)
    size, parts, info = H.bake(lab, sh)
    col_e = int(N.g(N.g(N.g(ch, "SeriesCollection", 1), "Interior"), "Color"))
    sh.Top = 400                                                    # chart out of the way; the bake stays
    bars = [d for d in info if d["fill"] and d["rgb"] == col_e and d["W"] > 9 and d["H"] > 4]
    x0 = min(d["L"] for d in bars); bars = [d for d in bars if abs(d["L"] - x0) < 1.5]
    lines = [d for d in info if not d["fill"] and d["W"] < 0.6 and d["H"] > 20]
    hmax = max(d["H"] for d in lines); xb = max(d["L"] for d in lines if d["H"] > 0.8 * hmax)
    ybot = max(d["T"] + d["H"] for d in info)
    out["bake"] = dict(x_axis=x0, x_last_grid=xb, bar_ends=[d["L"] + d["W"] for d in bars], bottom=ybot); save()
    M = s.Shapes.AddShape(1, xb - 40, ybot + 15, 60, 20); M.Fill.ForeColor.RGB = 0xC08000
    resize(M, "L", xb, "baked last gridline")
    e = max(d["L"] + d["W"] for d in bars)
    resize(M, "R", e, "baked longest East bar end")
    A = s.Shapes.AddShape(1, x0 + 15, ybot + 45, 40, 20); A.Fill.ForeColor.RGB = 0xC08000
    resize(A, "L", x0, "baked axis (bar left)")
finally:
    save()
    try: H.esc()
    except Exception: pass
    try: lab.close()
    except Exception as ex: print("close", ex)
