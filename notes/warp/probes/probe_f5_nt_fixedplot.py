"""F5 no-typing (variant `legend`: legend on, font autoscale off, plot automatic): does a plot area of fixed size stay fixed when Graph's chart area is widened in place, and
does the clamp gap then grow? (The plot width is set by COM here as a stand-in for a hand resize; a later
step does it with the mouse.) Takes the mouse inside the PowerPoint window it opens.

Usage: py probe_f5_nt_fixedplot.py [plot_width_pt] -> f5_nt_fixedplot.json
"""
import json, sys, time
import _f5_nt as N, _f5_lock as H

MODE = sys.argv[1] if len(sys.argv) > 1 else '200'
LEG = MODE == 'legend'
PW = None if LEG else float(MODE)
res = dict(plot_width=PW, runs=[])
lab, win, hw = N.new(rect=(420, 0, 1940, H.SH - 40))
try:
    win.ViewType = 1; win.View.Zoom = 100; time.sleep(1)
    sh = lab.s.Shapes.AddOLEObject(Left=100, Top=60, ClassName="MSGraph.Chart.8")
    print("chart inserted", flush=True)
    ch = sh.OLEFormat.Object; ds = ch.Application.DataSheet
    ch.ChartType = 57; N.put(ch, "HasLegend", LEG)
    if LEG: N.put(N.g(ch, "ChartArea"), "AutoScaleFont", False)
    for a_ in (1, 2): N.put(N.g(ch, "Axes", a_), "TickLabelPosition", -4142)
    ax = N.g(ch, "Axes", 2); N.put(ax, "MinimumScale", 0.0); N.put(ax, "MaximumScale", 100.0)
    pa = N.g(ch, "PlotArea")
    print("before: PA", [N.g(pa, k) for k in ("Left", "Width", "InsideLeft", "InsideWidth")], flush=True)
    if PW: N.put(pa, "Width", PW)
    print("after set: PA", [N.g(pa, k) for k in ("Left", "Width", "InsideLeft", "InsideWidth")], flush=True)
    H.refresh(sh)
    for xr in ((1050, 1200, 1350, 1500, 1650, 1800) if LEG else (1150, 1350, 1550, 1750)):
        H.esc(); H.esc(); ds.Cells(2, 4).Value = 50.0
        N.activate(sh); N.inplace_resize(xr)
        ca = N.g(N.g(ch, "ChartArea"), "Width")
        pav = [N.g(pa, k) for k in ("Left", "Width", "InsideLeft", "InsideWidth")]
        lg = [N.g(N.g(ch, "Legend"), k) for k in ("Left", "Width")] if LEG else None
        N.bar_drag(1, H.SW + 200)
        V = ds.Cells(2, 4).Value
        r = dict(release=xr, CA=ca, PA=pav, legend=lg, V=V, gap_pt=(V / 100 - 1) * pav[3])
        res["runs"].append(r); print(r, flush=True)
        json.dump(res, open(f"f5_nt_fixedplot_{MODE}.json", "w"), indent=1)
finally:
    json.dump(res, open(f"f5_nt_fixedplot_{MODE}.json", "w"), indent=1)
    try: H.esc(); H.esc()
    except Exception: pass
    lab.close()
