# P5 / Microsoft Graph object - first findings (2026-12-22, current Microsoft 365, build 16.0.20625)

Scripts: `notes/warp/probes/probe_graph_embed.py`, `probe_graph2.py`, `probe_graph3.py`, `fg.py` (helpers).
COM was used for observation and setup only; nothing below is a UI construction yet.

**Measured**
- `MSGraph.Chart.8` is registered and `GRAPH.EXE` is installed. A Graph chart embeds
  (`Shapes.AddOLEObject`, ProgID `MSGraph.Chart.8`); user reports Insert > Object does the same.
- Its object model is the old Graph one: `Chart.ChartType` accepts `xlXYScatter` (-4169);
  `Series.Trendlines().Add(3, 6)` succeeded and reads back Type 3 (polynomial), Order 6.
  So P5 check 3 (order-6 polynomial trendline) is *available* in this version.
- The data sheet is reachable: `Chart.Application.DataSheet.Cells(r, c).Value` reads and writes.
  This is the read-out channel for P5 check 1 (values after a drag).
- Series objects expose `Points`, `Trendlines`, `Smooth`, `Border`, but no `Values`/`XValues`.
  `Point.Left/Top` are not exposed either, so marker pixel positions must come from the axis
  scales and plot-area inside rectangle, or from a screenshot.

**Not yet measured**
- Whether a marker can be dragged and the data sheet value changes (check 1), exactness (2).
- Whether trendline interpolates exactly (3), EMF bake and ungroup (4), reopen (5).
- Screenlocking exactness for ordinary shape drags (the first item in the agreed order).

**Tooling problem, unresolved**
Calling `SetForegroundWindow` (with an Alt-key tap) on the PowerPoint window made the existing COM
proxies report "Object is not connected to server", so the drag script could not continue. Reading
the screen when PowerPoint is not in front captures the wrong window, and a mouse drag would hit it.
Next try: bring PowerPoint forward before creating any COM objects, or drop the Alt tap.
Several scratch presentations from crashed runs may still be open in PowerPoint; they are the
unsaved ones numbered above Presentation1 (Presentation1 is the user's and was not touched).

## Update: drag test (probe `probe_graph_drag.py` lineage; `_g5.py` scratch, screenshots `graph_*.png`)

Setup: Graph object activated in place (`DoVerb(1)`), Data > Series in Columns by UI, 7 points
(x = 1..7, y = 2,5,3,3,5,2,1), marker size 9. Marker pixels found from screenshots (red blobs), the
point selected by click (name box confirms `Series "y" Point "4"`), then a slow left-button drag
(60 steps of 30 ms, 45 px up and 45 px up + 40 px right), data sheet read back through COM.

| Chart type | Selected | Result of drag |
|---|---|---|
| XY scatter, markers only | point 4 | data sheet unchanged; the press selected/moved the **plot area** |
| Line with markers | point 5 | data sheet unchanged; markers unchanged |

**Superseded (batch 2, `PROBE-RESULTS-batch2.md` F5):** a 2-D column drag *does* edit the data in current 365 Graph once the point is properly selected (click, click, click the top edge, drag the top handle): 3 → 3.437. The XY/line negatives below were most likely selection failures.

So in current Microsoft 365 the Graph object does **not** edit data by dragging a marker (P5 check 1
fails here), consistent with the recalled removal. Not tested: older PowerPoint (needs the ruling
in §4 question 1), and whether the cursor ever changes to the edit crosshair. Checks 2-5 are moot
for the drag route in this version. What the Graph object does give (all by COM, UI route unchecked):
XY scatter, order-6 polynomial trendline, readable data sheet.

Tooling notes: the old probes' pattern (`Lab`, `win.Activate()`, pywinauto `set_focus()`) works.
My own `SetForegroundWindow` plus Alt-tap helper broke COM proxies; do not reuse it.
