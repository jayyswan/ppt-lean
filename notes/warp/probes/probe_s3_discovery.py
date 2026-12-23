"""Probe S3 (PLAN-probes-screenlock): discovery sweep of sliders / spinners / drag controls.
UI Automation lists every Slider, Spinner, ScrollBar, Thumb, and numeric Edit under the PowerPoint
window, for each object type selected, in each ribbon tab and in the Format pane (sections expanded).
COM only creates objects and selects them. Opens its own presentation; takes the screen.
Usage: py probe_s3_discovery.py [KIND ...]   kinds: shape chart smartart picture text
Output: s3_discovery.json, s3_discovery.csv"""
import time, ctypes, sys, json, csv
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from pywinauto import Desktop
from warplab import Lab

kinds = sys.argv[1:] or ["shape", "text", "picture", "chart", "smartart"]
TYPES = ("Slider", "Spinner", "ScrollBar", "Thumb")
rows = []
lab = Lab(visible=True)
S = lab.s


def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h)


def scan(kind, ctx):
    w = uiwin()
    seen = set()
    try:
        els = w.wrapper_object().descendants()
    except Exception as e:
        print("scan failed", e); return
    for c in els:
        try:
            ei = c.element_info; ct = ei.control_type
            name = ei.name or ""; aid = ei.automation_id or ""
            numeric_edit = ct == "Edit" and name and any(k in name for k in (
                "Size", "Width", "Height", "Distance", "Angle", "Blur", "Transparency", "Radius",
                "Gap", "Overlap", "Explosion", "Hole", "Degrees", "Rotation", "Position", "Scale"))
            if ct in TYPES or numeric_edit:
                key = (ct, name, aid, ctx)
                if key in seen: continue
                seen.add(key)
                val = ""
                try: val = c.get_value() if hasattr(c, "get_value") else ""
                except Exception: pass
                rows.append(dict(kind=kind, ctx=ctx, type=ct, name=name, aid=aid, value=val))
        except Exception:
            pass
    print(f"  [{kind}/{ctx}] total controls so far {len(rows)}")


def sweep_tabs(kind):
    w = uiwin().wrapper_object()
    tabs = [t for t in w.descendants(control_type="TabItem")]
    names = []
    for t in tabs:
        try:
            if t.is_visible(): names.append(t.window_text())
        except Exception: pass
    print(kind, "tabs:", names)
    for nm in names:
        try:
            t = [x for x in uiwin().wrapper_object().descendants(control_type="TabItem")
                 if x.window_text() == nm][0]
            t.select(); time.sleep(0.7)
            scan(kind, "tab:" + nm)
        except Exception as e:
            print("  tab fail", nm, e)


def pane_items(kind_ctrl):
    w = uiwin().wrapper_object()
    return [c for c in w.descendants(control_type=kind_ctrl) if c.rectangle().left > 1500]


def expand_sections(kind, sub):
    """Open each section alone, scan it, collapse it again."""
    names = []
    for g in pane_items("Group"):
        try:
            nm = g.window_text()
            if nm: names.append(nm)
        except Exception: pass
    scan(kind, "pane:" + sub + "/(initial)")
    for nm in names:
        try:
            g = [x for x in pane_items("Group") if x.window_text() == nm][0]
            h0 = g.rectangle().height()
            b = [x for x in g.children() if x.element_info.control_type == "Button"][0]
            b.click_input(); time.sleep(0.5)
            g = [x for x in pane_items("Group") if x.window_text() == nm][0]
            h1 = g.rectangle().height()
            scan(kind, "pane:" + sub + "/" + nm)
            if h1 > h0:
                b = [x for x in g.children() if x.element_info.control_type == "Button"][0]
                b.click_input(); time.sleep(0.4)
        except Exception as e:
            print("  section fail", nm, repr(e)[:80])


def open_pane(kind):
    try:
        lab.app.CommandBars.ExecuteMso("ObjectFormatDialog"); time.sleep(2)
    except Exception as e:
        print("pane open failed", e); return
    tabs = [t.window_text() for t in pane_items("TabItem")]
    print(kind, "pane tabs", tabs)
    for tn in tabs:
        try:
            [t for t in pane_items("TabItem") if t.window_text() == tn][0].select(); time.sleep(0.8)
        except Exception: continue
        subs = [i.window_text() for i in pane_items("ListItem")]
        print("  subtabs", tn, subs)
        if not subs: expand_sections(kind, tn)
        for sn in subs:
            try:
                [i for i in pane_items("ListItem") if i.window_text() == sn][0].select(); time.sleep(0.8)
                expand_sections(kind, tn + "/" + sn)
            except Exception as e:
                print("  sub fail", sn, repr(e)[:80])


def mk(kind):
    for sh in list(S.Shapes): sh.Delete()
    if kind == "shape":
        sh = S.Shapes.AddShape(1, 150, 150, 200, 120)
    elif kind == "text":
        sh = S.Shapes.AddTextbox(1, 150, 150, 300, 80); sh.TextFrame2.TextRange.Text = "Abc"
    elif kind == "picture":
        import tempfile, os
        fn = os.path.join(tempfile.gettempdir(), "s3.png")
        S.Shapes.AddShape(9, 0, 0, 100, 100).Export(fn, 2) if False else None
        # fall back: copy a shape as picture
        tmp = S.Shapes.AddShape(9, 150, 150, 120, 120); tmp.Copy()
        sh = S.Shapes.PasteSpecial(DataType=6)(1); tmp.Delete()
    elif kind == "chart":
        sh = S.Shapes.AddChart2(-1, 51, 100, 100, 400, 280)
    elif kind == "smartart":
        lay = lab.app.SmartArtLayouts(1)
        for L in lab.app.SmartArtLayouts:
            if L.Name == "Basic Cycle": lay = L; break
        sh = S.Shapes.AddSmartArt(lay, 100, 100, 400, 300)
    sh.Select(); time.sleep(1.0)
    return sh


try:
    win = lab.p.Windows(1); win.Activate(); win.WindowState = 3
    time.sleep(1.0)
    for k in kinds:
        print("==", k)
        try:
            mk(k)
            sweep_tabs(k)
            open_pane(k)
        except Exception as e:
            print("kind failed", k, repr(e))
finally:
    with open("s3_discovery.json", "w", encoding="utf8") as f: json.dump(rows, f, indent=1)
    with open("s3_discovery.csv", "w", newline="", encoding="utf8") as f:
        wr = csv.DictWriter(f, fieldnames=["kind", "ctx", "type", "name", "aid", "value"])
        wr.writeheader(); wr.writerows(rows)
    lab.close()
print("rows:", len(rows))
