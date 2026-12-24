"""Why did M's left side not snap onto the bake's last gridline in the full run? Same layout as the full run
(bar chart, legend on, font autoscale off, no tick labels, axis frozen), baked over the chart. Tries the
resize from above the chart and from below, with the chart under the bake and then moved away, and lists
every baked part whose left or right side lies within 6 pt of the gridline.

Usage: py probe_f5_nt_resizesnap2.py -> f5_nt_resizesnap2.json
"""
import ctypes, json, random, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import _f5_nt as N, _f5_lock as H

N.FAST = True
random.seed(5)
out = dict(tests=[])
def save(): json.dump(out, open("f5_nt_resizesnap2.json", "w"), indent=1, default=str)

lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
try:
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    px, py = N.pxf(win)
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    s = lab.s

    def resize(S, side, x_target, label, misses=(-3, -2, 2, 3)):
        res = []
        for attempt in range(3):
            H.focus(); S.Select(); time.sleep(0.3)
            xe = S.Left if side == "L" else S.Left + S.Width
            yh = py(S.Top + S.Height / 2); miss = random.choice(misses)
            N.drag(px(xe), yh, px(x_target) + miss, yh, dwell=0.5)
            got = S.Left if side == "L" else S.Left + S.Width
            res.append(dict(miss=miss, got=got, err=got - x_target)); H.esc()
            if abs(got - x_target) < 1e-3: break
        rec = dict(label=label, target=x_target, tries=res, ok=abs(res[-1]["err"]) < 1e-3)
        out["tests"].append(rec); save(); print(rec, flush=True)

    sh = s.Shapes.AddOLEObject(Left=150, Top=90, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; ch.ChartType = 57
    N.put(ch, "HasLegend", True); N.put(N.g(ch, "ChartArea"), "AutoScaleFont", False)
    for a_ in (1, 2): N.put(N.g(ch, "Axes", a_), "TickLabelPosition", -4142)
    ax = N.g(ch, "Axes", 2)
    N.put(ax, "MinimumScale", N.g(ax, "MinimumScale")); N.put(ax, "MaximumScale", N.g(ax, "MaximumScale"))
    H.refresh(sh)
    col_e = int(N.g(N.g(N.g(ch, "SeriesCollection", 1), "Interior"), "Color"))
    size, parts, info = H.bake(lab, sh)
    lines = [d for d in info if not d["fill"] and d["W"] < 0.6 and d["H"] > 20]
    hmax = max(d["H"] for d in lines); x_b = max(d["L"] for d in lines if d["H"] > 0.8 * hmax)
    near = []
    for d in info:
        for side, x in (("L", d["L"]), ("R", d["L"] + d["W"])):
            if abs(x - x_b) < 6:
                near.append(dict(name=d["shape"].Name, type=d["shape"].Type, side=side, x=x, W=d["W"], H=d["H"],
                                 T=d["T"], fill=d["fill"]))
    out.update(x_b=x_b, sh=(sh.Left, sh.Top, sh.Width, sh.Height), near=near,
               gridlines=[(d["L"], d["T"], d["H"]) for d in lines]); save()
    print("near", near, flush=True)
    ybot = max(d["T"] + d["H"] for d in info)
    out["px_x_b"] = px(x_b); print("px of gridline", px(x_b), flush=True)
    M1 = s.Shapes.AddShape(1, x_b + 15, 60, 40, 16)
    resize(M1, "L", x_b, "above, chart under bake")
    M2 = s.Shapes.AddShape(1, x_b + 15, ybot + 8, 40, 16)
    resize(M2, "L", x_b, "below, chart under bake")
    sh.Top = 420
    M3 = s.Shapes.AddShape(1, x_b + 15, 60, 40, 16)
    resize(M3, "L", x_b, "above, chart moved away")
finally:
    save()
    try: H.esc()
    except Exception: pass
    try: lab.close()
    except Exception as ex: print("close", ex)
