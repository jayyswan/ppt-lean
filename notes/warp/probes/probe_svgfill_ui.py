"""Probe 41c: the user's route driven through the real UI (UI Automation), for the steps
where COM might differ from a click: Text Fill > Picture > From a File, the Transform gallery,
Copy, Paste Special > Picture (Enhanced Metafile), Ungroup. COM only creates the text box,
selects shapes and reads results back. Takes the screen.

Usage: py probe_svgfill_ui.py STEP [args]
  menu            list the Text Fill menu items (exploration)
  run PIC WARP    full route with picture file PIC and gallery item WARP (e.g. Inflate)
Results appended to svgfill_ui.json.
"""
import ctypes, json, os, sys, threading, time
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from pywinauto import Desktop, keyboard
from warplab import Lab
import probe_svgfill as P
import probe_svgfill_matrix as M

lab = Lab(visible=True)


def uiwin():
    t = lab.p.Name.split(".")[0]
    h = [x for x in Desktop(backend="uia").windows() if t in x.window_text()][0].handle
    return Desktop(backend="uia").window(handle=h).wrapper_object()


def all_windows(w):
    return list(Desktop(backend="uia").windows()) + list(w.descendants(control_type="Window"))


def find(root, name=None, ctype=None, aid=None, timeout=5.0, partial=False):
    t0 = time.time()
    while time.time() - t0 < timeout:
        for c in root.descendants(control_type=ctype) if ctype else root.descendants():
            try:
                n = c.window_text()
                if name is not None and not ((name in n) if partial else (n == name)): continue
                if aid and c.element_info.automation_id != aid: continue
                return c
            except Exception:
                continue
        time.sleep(0.3)
    raise LookupError(f"{name!r} {ctype} {aid}")


def find_any(w, **kw):
    for r in [w] + all_windows(w):
        try: return find(r, timeout=0.5, **kw)
        except LookupError: pass
    raise LookupError(str(kw))


def shape_format_tab(w):
    tab = find(w, "Shape Format", "TabItem", partial=True)
    tab.select(); time.sleep(0.8)


def text_fill_menu(w):
    shape_format_tab(w)
    # the split button's dropdown arrow
    cands = [c for c in w.descendants() if c.window_text() == "Text Fill"]
    info = [(c.element_info.control_type, c.element_info.automation_id) for c in cands]
    btn = [c for c in cands if c.element_info.control_type in ("SplitButton", "MenuItem", "Button")]
    b = btn[0]
    try:
        b.expand()
    except Exception:
        kids = [k for k in b.descendants() if k.element_info.control_type == "Button"]
        (kids[-1] if kids else b).click_input()
    time.sleep(1.0)
    return info


def menu_items(w):
    out = []
    for r in all_windows(w) + [w]:
        for c in r.descendants(control_type="MenuItem"):
            t = c.window_text()
            if t and t not in out: out.append(t)
    return out


def ui_picture_fill(w, pic):
    text_fill_menu(w)
    item = find_any(w, name="Picture...", ctype="MenuItem")
    threading.Thread(target=item.invoke, daemon=True).start(); time.sleep(2.5)
    # "Insert Pictures" chooser: From a File
    try:
        ff = find_any(w, name="From a File", partial=True)
        threading.Thread(target=ff.invoke, daemon=True).start(); time.sleep(2.0)
    except LookupError:
        pass
    ed = find_any(w, name="File name:", ctype="Edit")
    ed.set_focus(); time.sleep(0.2)
    keyboard.send_keys("^a{DEL}", pause=0.1)
    keyboard.send_keys(pic.replace("(", "{(}").replace(")", "{)}"), with_spaces=True, pause=0.01)
    time.sleep(0.3); keyboard.send_keys("{ENTER}"); time.sleep(2.5)


def ui_transform(w, warp):
    shape_format_tab(w)
    te = find(w, "Text Effects", partial=True)
    try: te.expand()
    except Exception: te.click_input()
    time.sleep(1.0)
    tr = find_any(w, name="Transform", ctype="MenuItem")
    try: tr.expand()
    except Exception: tr.click_input()
    time.sleep(1.2)
    it = find_any(w, name=warp, ctype="ListItem")
    it.click_input(); time.sleep(1.0)


def ui_copy_paste_emf(w):
    keyboard.send_keys("^c"); time.sleep(1.0)
    keyboard.send_keys("^%v"); time.sleep(2.0)          # Paste Special dialog
    d = [x for x in all_windows(w) if x.window_text() == "Paste Special"][0]
    lst = find(d, ctype="List")
    opts = [i.window_text() for i in lst.descendants(control_type="ListItem")]
    it = [i for i in lst.descendants(control_type="ListItem") if "Enhanced Metafile" in i.window_text()][0]
    it.select(); time.sleep(0.3)
    ok = find(d, "OK", "Button")
    threading.Thread(target=ok.invoke, daemon=True).start(); time.sleep(2.0)
    return opts


def ui_ungroup():
    keyboard.send_keys("^+g"); time.sleep(1.5)
    keyboard.send_keys("{ENTER}"); time.sleep(1.5)     # "convert to drawing object?" Yes


if __name__ == "__main__":
    step = sys.argv[1] if len(sys.argv) > 1 else "menu"
    rec = dict(step=step, args=sys.argv[2:])
    try:
        win = lab.p.Windows(1); win.Activate(); win.WindowState = 3
        tb = lab.textbox(os.environ.get("SVGFILL_TEXT", "█"), size=int(os.environ.get("SVGFILL_SIZE", "200")), box=(80, 60, 560, 320)); tb.Name = "TXT"
        tb.Select(); time.sleep(0.8)
        w = uiwin(); w.set_focus()
        if step == "menu":
            rec["text_fill_controls"] = text_fill_menu(w)
            rec["items"] = menu_items(w); keyboard.send_keys("{ESC}{ESC}")
        elif step == "run":
            pic, warp = sys.argv[2], sys.argv[3]
            ui_picture_fill(w, pic)
            z = P.save_zip(lab, "ui_filled")
            x = z.read("ppt/slides/slide1.xml").decode()
            tx = P.shape_xml(x, "TXT") or ""
            import re
            rp = re.search(r"<a:rPr.*?</a:rPr>", tx, re.S)
            rec["rPr"] = rp.group(0)[:1500] if rp else None
            tb.Select(); time.sleep(0.5)
            ui_transform(w, warp)
            rec["warp"] = tb.TextFrame2.WarpFormat
            M.screen_grab(lab, tb, os.path.join(P.OUT, f"ui_{warp.replace(':', '')}_{len(tb.TextFrame2.TextRange.Text)}_screen.png"))
            tb.Select(); time.sleep(0.5); w.set_focus()
            rec["paste_options"] = ui_copy_paste_emf(w)
            n = lab.s.Shapes.Count; pic_sh = lab.s.Shapes(n); pic_sh.Name = "EMFPIC"
            z = P.save_zip(lab, "ui_emf")
            x = z.read("ppt/slides/slide1.xml").decode()
            px = P.shape_xml(x, "EMFPIC")
            rid = re.findall(r'r:embed="(rId\d+)"', px)
            f = [P.media_of(z, x, r) for r in rid]
            emf = [q for q in f if q and q.endswith(".emf")]
            if emf:
                from emfparse import dissect, summary
                data = z.read("ppt/media/" + emf[0])
                open(os.path.join(P.OUT, f"ui_{warp.replace(':', '')}.emf"), "wb").write(data)
                rec["emf"] = summary(dissect(data))
            pic_sh.Select(); time.sleep(0.5)
            ui_ungroup()
            rec["after_ungroup"] = [(lab.s.Shapes(i).Name, lab.s.Shapes(i).Type)
                                    for i in range(1, lab.s.Shapes.Count + 1)]
    except Exception as e:
        rec["error"] = repr(e)[:400]
    finally:
        lab.close()
    print(json.dumps(rec, indent=1))
    old = json.load(open("svgfill_ui.json")) if os.path.exists("svgfill_ui.json") else []
    json.dump(old + [rec], open("svgfill_ui.json", "w"), indent=1)
