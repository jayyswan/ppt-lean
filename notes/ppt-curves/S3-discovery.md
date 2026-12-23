# S3 discovery sweep (PLAN-probes-screenlock §3.3) - partial

Script `notes/warp/probes/probe_s3_discovery.py` (UI Automation; COM only creates and selects).
Data: `s3_discovery_shape.{json,csv}`, `s3_discovery_other.{json,csv}` in that folder.

**Measured (shape and text box, Format pane, every section opened in turn):**
sliders/spinners exist for Fill and Line transparency, Line width, Shadow (Transparency, Size, Blur,
Angle, Distance), Reflection (Transparency, Size, Blur, Distance), Glow (Size, Transparency),
Soft Edges (Size), 3-D Format (Width, Height, Size, Angle), 3-D Rotation (X, Y, Z, Perspective,
Distance from ground), Size (Height, Width, Rotation, Scale H/W), Position, margins. Text Options
repeats the effects set. Ribbon: Transitions (Duration, After), Animations (Duration, Delay).
New relative to §3.2: Shadow Angle, all 3-D Format and 3-D Rotation spinners.

**Not covered (gaps, do not treat as "none"):**
- Glow/Reflection sliders only partly captured (scan caught some, not all).
- Picture, chart, SmartArt runs returned almost nothing new (one chart spinner "Custom angle"):
  the picture run likely lacked the Picture-corrections pane, and the chart/SmartArt panes need the
  specific element selected (series, axis, plot area, node), which the script does not do yet.
- On-canvas handles (adjust, connector, crop, motion path) not enumerated.
- Nothing yet on S0 (stored resolution), S1 (geometry), S2 (drag targets), or P1-P5.
