"""F5 no-typing: one value set without typing or aim, end to end. Takes the mouse (only inside the PowerPoint
window it opens).

1. Edge rectangle (drawn first): its right side dragged past the screen edge lands on the last pixel column.
2. Default MSGraph chart, sample data; menu picks: Bar, no legend, no tick labels, axis Auto unticked.
3. A helper rectangle whose left side is the constructed position L (placed by COM: stands in for the
   P-construction). The chart is dragged with the mouse until its left edge snaps to the helper's left side.
4. In place, Graph's right border is dragged past the screen edge: it lands 5 px inside the last column.
5. The East 3rd-Qtr bar is selected and dragged past Graph's frame: Graph stores the value at its clamp.
The press positions in 3-5 are deliberately jittered: none of them is supposed to matter.

Usage: py probe_f5_nt_snap.py [frame_width_pt ...] -> f5_nt_snap.json
"""
import ctypes, json, random, sys, time
ctypes.windll.shcore.SetProcessDpiAwareness(2)
import win32gui
import _f5_nt as N, _f5_lock as H

WS = [float(x) for x in sys.argv[1:]] or [700.0, 520.0, 860.0, 610.0, 400.0]
SW = H.SW
out = dict(widths=WS, runs=[])
lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
random.seed(1)
try:
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    px, py = N.pxf(win)
    kx = (px(500) - px(100)) / 400.0
    ptx = lambda X: 100 + (X - px(100)) / kx
    cb = lab.app.CommandBars
    if cb.GetPressedMso("SnapToGrid"): cb.ExecuteMso("SnapToGrid")
    if not cb.GetPressedMso("SnapToShapes"): cb.ExecuteMso("SnapToShapes")
    out["snap"] = dict(grid=cb.GetPressedMso("SnapToGrid"), shapes=cb.GetPressedMso("SnapToShapes"))
    # 1. edge rectangle
    rect = lab.s.Shapes.AddShape(1, ptx(SW - 200), 20, 60, 30); rect.Fill.ForeColor.RGB = 0x00C000
    H.focus(); rect.Select(); time.sleep(0.8)
    hx, hy = px(rect.Left + rect.Width), py(rect.Top + rect.Height / 2)
    H.gdrag(hx, hy, SW + 300, hy, steps=60)
    R = rect.Left + rect.Width
    out["edge"] = dict(R=R, px=px(R), px_minus=px(R - 0.4), px_plus=px(R + 0.4), x0=px(0), kx=kx); print(out["edge"], flush=True)
    if abs(px(R) - (SW - 1)) > 1: raise RuntimeError(f"edge rectangle at {px(R)}")
    H.esc()
    # 2. chart
    sh = lab.s.Shapes.AddOLEObject(Left=ptx(700), Top=90, ClassName="MSGraph.Chart.8")
    ch = sh.OLEFormat.Object; ds = ch.Application.DataSheet
    ch.ChartType = 57; N.put(ch, "HasLegend", False)
    for a_ in (1, 2): N.put(N.g(ch, "Axes", a_), "TickLabelPosition", -4142)
    ax = N.g(ch, "Axes", 2); lo, hi = N.g(ax, "MinimumScale"), N.g(ax, "MaximumScale")
    N.put(ax, "MinimumScale", lo); N.put(ax, "MaximumScale", hi); out["axis"] = (lo, hi)
    H.refresh(sh)
    for w in WS:
        run = dict(target_frame_w=w)
        H.esc(); H.esc()
        ds.Cells(2, 4).Value = 90.0                                           # test reset only
        # 3. helper rectangle at the constructed left position; mouse-drag the chart to snap onto it
        L = R - 5 / kx - w                                                    # left edge that should give frame width w
        helper = lab.s.Shapes.AddShape(1, L, sh.Top + sh.Height + 30, 40, 25); helper.Fill.ForeColor.RGB = 0xC08000
        N.activate(sh); N.inplace_resize(px(sh.Left) + 380); H.esc(); H.esc()   # shrink first (any width)
        H.refresh(sh)
        H.focus()
        gx, gy = px(sh.Left + 40), py(sh.Top + 40)
        H.gclick(gx, gy); time.sleep(1.0)                                     # select the chart
        miss = random.choice([-3, -2, 2, 3])                                  # aim a few px off the helper's side
        dx = px(L) - px(sh.Left) + miss
        jx, jy = random.randint(-15, 15), random.randint(-15, 15)
        H.gdrag(gx + jx, gy + jy, gx + jx + dx, gy + jy, steps=60); time.sleep(1.0)
        run.update(helper_L=L, chart_L=sh.Left, snapped=abs(sh.Left - L) < 1e-3, miss_px=miss)
        H.esc()
        # 4. in place: right border past the screen edge
        N.activate(sh)
        r0 = N.rects()
        r1 = N.inplace_resize(SW + 300)
        run.update(graph_before=r0["GRAPH:"], graph_after=r1["GRAPH:"], frame_w=sh.Width,
                   CA=N.g(N.g(ch, "ChartArea"), "Width"), IW=N.g(N.g(ch, "PlotArea"), "InsideWidth"))
        # 5. bar past the frame
        N.bar_drag(1, SW + 300, x_press=None)
        V = ds.Cells(2, 4).Value
        run["V"] = V
        iw = run["IW"]
        run["V_model"] = lo + (hi - lo) * (1 + 7.5 / iw)
        out["runs"].append(run); print(run, flush=True)
        H.esc(); H.esc()
        helper.Delete()
finally:
    json.dump(out, open("f5_nt_snap.json", "w"), indent=1, default=str)
    try: lab.close()
    except Exception as e: print("close", e)
