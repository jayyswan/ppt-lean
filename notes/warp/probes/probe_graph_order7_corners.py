"""Degree > 6 trendline probe, phase D: the dialog corners left after phase B. Mouse on Graph's own dialog only.

  D1  press and hold the Order up arrow (autorepeat) for 3 s at order 6
  D2  mouse wheel over the Order spinner, 6 notches up
  D3  Moving Average, Period up arrow to 9, OK; then Ctrl+Z / Ctrl+Y in Graph, reopening the dialog after each to
      read which type is selected and what Order / Period show (does undo restore a stale shared value?)
  D4  with a moving average of period 9 in place, reopen, pick Polynomial, OK; read by COM

Usage: py probe_graph_order7_corners.py -> graph_order7_corners.json
"""
from _order7_ui import *
from _order7_ui import res, log

D = res["D"] = {}


def open_dlg():
    gx0, gy0, gx1, gy1 = N.rects()["GRAPH:"]
    H.gclick(gx0 + 12, gy0 + 12); time.sleep(0.8)
    before = set(dialogs())
    for i in range(14):
        key(0x28); key(0x31, (0x11,)); time.sleep(1.2)
        new = [h for h in dialogs() if h not in before]
        for h in new:
            if "Trendline" in win32gui.GetWindowText(h): return h
        for h in new: esc_dlg(h)
    raise RuntimeError("no Format Trendline dialog")


class Dlg:
    def __init__(self, h):
        self.h = h; self.goto_type()

    def ui(self): return uia_dump(self.h)

    def find(self, ct, name, d=None):
        d = d or self.ui(); m = [c for c in d if c["ct"] == ct and c["name"] == name]; return m[0] if m else None

    def click(self, c, fx=0.5, fy=0.5):
        l, t_, r, b_ = c["rect"]; dclick(self.h, l + (r - l) * fx, t_ + (b_ - t_) * fy)

    def goto_type(self):
        self.click(self.find("TabItem", "Type")); time.sleep(0.6)
        d = self.ui(); self.so = self.find("Spinner", "Order:", d); self.sp = self.find("Spinner", "Period:", d)

    def vals(self):
        from pywinauto import Desktop
        pv = {}
        for c in self.ui():
            if c["ct"] == "Pane":
                cy = (c["rect"][1] + c["rect"][3]) / 2
                if self.so["rect"][1] <= cy <= self.so["rect"][3]: pv["order"] = c["name"]
                if self.sp["rect"][1] <= cy <= self.sp["rect"][3]: pv["period"] = c["name"]
        w = Desktop(backend="uia").window(handle=self.h)
        for rb in w.descendants(control_type="RadioButton"):
            try:
                if rb.is_selected(): pv["type"] = rb.element_info.name
            except Exception: pass
        return pv

    def arrow_pt(self, sp_, up=True):
        l, t_, r, b_ = sp_["rect"]; return r - 9, t_ + (b_ - t_) * (0.27 if up else 0.73)

    def arrow(self, sp_, up=True): dclick(self.h, *self.arrow_pt(sp_, up))

    def ok(self):
        self.click(self.find("Button", "OK")); time.sleep(1.5)
        if win32gui.IsWindow(self.h) and win32gui.IsWindowVisible(self.h):
            log("dialog still open after OK"); esc_dlg(self.h)

    def cancel(self): esc_dlg(self.h); time.sleep(0.5)


N.FAST = True
lab, win, hw = N.new()
try:
    sh, ch, ds = graph_xy(lab, Y, X)
    s = wc.Dispatch(getm(ch, "SeriesCollection", 1))
    t = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Add", 3, 6))
    N.activate(sh); time.sleep(1)
    d = Dlg(open_dlg()); D["start"] = d.vals(); log("start", D["start"])
    # D1: hold the up arrow
    x, y = d.arrow_pt(d.so)
    root = win32gui.GetAncestor(win32gui.WindowFromPoint((int(x), int(y))), 2); assert root == d.h
    u.SetCursorPos(int(x), int(y)); time.sleep(0.2); u.mouse_event(2, 0, 0, 0, 0); time.sleep(3.0)
    u.mouse_event(4, 0, 0, 0, 0); time.sleep(0.5); D["D1_hold"] = d.vals(); log("D1 hold up 3 s", D["D1_hold"])
    # D2: wheel over the spinner's edit box
    l, t_, r, b_ = d.so["rect"]; cx, cy = (l + r - 18) / 2, (t_ + b_) / 2
    root = win32gui.GetAncestor(win32gui.WindowFromPoint((int(cx), int(cy))), 2); assert root == d.h
    u.SetCursorPos(int(cx), int(cy)); time.sleep(0.2)
    for _ in range(6): u.mouse_event(0x0800, 0, 0, 120, 0); time.sleep(0.25)
    D["D2_wheel"] = d.vals(); log("D2 wheel up x6", D["D2_wheel"])
    # D3: moving average, period 9, OK, then undo / redo
    d.click(d.find("RadioButton", "Moving Average")); time.sleep(0.4)
    for _ in range(7): d.arrow(d.sp)
    D["D3_set"] = d.vals(); log("D3 set", D["D3_set"]); d.ok()
    d = Dlg(open_dlg()); D["D3_after_ok"] = d.vals(); log("D3 after OK", D["D3_after_ok"]); d.cancel()
    for nm, vk in (("undo", 0x5A), ("redo", 0x59), ("undo2", 0x5A)):
        gx0, gy0, _, _ = N.rects()["GRAPH:"]; H.gclick(gx0 + 12, gy0 + 12); time.sleep(0.5)
        key(vk, (0x11,)); time.sleep(1.0)
        d = Dlg(open_dlg()); D[f"D3_{nm}"] = d.vals(); log("D3", nm, D[f"D3_{nm}"]); d.cancel()
    # D4: from whatever is in place now, go to moving average 9 if needed, then pick Polynomial, OK
    d = Dlg(open_dlg())
    if d.vals().get("type") != "Moving Average":
        d.click(d.find("RadioButton", "Moving Average")); time.sleep(0.4)
        for _ in range(7): d.arrow(d.sp)
        d.ok(); d = Dlg(open_dlg())
    D["D4_before"] = d.vals()
    d.click(d.find("RadioButton", "Polynomial")); time.sleep(0.4); D["D4_shown"] = d.vals(); d.ok()
    log("D4", D["D4_before"], "->", D["D4_shown"])
    time.sleep(0.5); H.esc(); H.esc(); time.sleep(0.8)
    tt = wc.Dispatch(getm(wc.Dispatch(getm(s, "Trendlines")), "Item", 1)); D["D4_com"] = tstate(tt)
    log("D4 COM", D["D4_com"])
finally:
    try:
        for h in dialogs():
            if "Format" in win32gui.GetWindowText(h): esc_dlg(h)
    except Exception: pass
    json.dump(res, open("graph_order7_corners.json", "w"), indent=1, default=str)
    time.sleep(1); lab.close()
