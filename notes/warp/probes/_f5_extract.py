"""Final step of probe_f5_nt_full.py: take the baked trendline out of the chart as the graph of P itself.

The baked trendline is V(s) = hi (1 + beta + alpha P(s)) drawn over the categories, s = (x - 4)/3 from -1 at
category 1 to +1 at category 7. Two gridlines at known values v1 < v2 bracket it. By mouse:
  1. group the trendline with those two gridlines and stretch the group vertically, by a snap, to the height
     (v2 - v1)/(alpha hi) units: one unit of P is then one unit square tall. Ungroup.
  2. stretch the trendline horizontally, by a snap, to 2 units wide: s then runs over 2 units.
  3. snap two rectangles A1, A2 (1 unit wide, (hi(1 + beta) - v1)/(alpha hi) units tall) side by side onto the lower
     gridline, starting at the trendline's left end: their top edge is the line P = 0 from s = -1 to s = 1, and
     the side between them is s = 0.
  4. copy square b0 from the input slide and snap it onto the axis at s = 0: the curve passes through its far
     corner, since P(0) = b0.
All lengths are rational multiples of the unit (shortcut shapes); every placement is a mouse snap. The result is
checked by reading the curve back from the saved file in units of the unit square.
"""
import random, re, time, zipfile
from fractions import Fraction
import numpy as np
import _f5_nt as N, _f5_lock as H
from warplab import _parse_geom, nodes

DEBUG = None                                    # a folder: screenshots before each resize


class Mouse:
    def __init__(self, slide, px, py, out, save):
        self.s, self.px, self.py, self.out, self.save = slide, px, py, out, save

    @staticmethod
    def side(S, sd):
        return {"L": S.Left, "R": S.Left + S.Width, "T": S.Top, "B": S.Top + S.Height}[sd]

    def move(self, S, tag, x=None, y=None, grab=(8, 8), tol=1e-3):
        """Drag S (grabbed `grab` pt in from its top-left corner) until x = (side, target) and/or
        y = (side, target) snap."""
        px, py, tries = self.px, self.py, []
        offx = lambda: x and abs(self.side(S, x[0]) - x[1]) >= tol
        offy = lambda: y and abs(self.side(S, y[0]) - y[1]) >= tol
        for attempt in range(7):
            # each retry drags only along the axes still off: a competing guide can pull one axis off a little
            ax_, ay_ = offx(), offy()
            if attempt == 0: ax_, ay_ = bool(x), bool(y)
            H.focus(); gx, gy = px(S.Left + grab[0]), py(S.Top + grab[1])
            H.gclick(gx, gy); N.W(1.0, 0.4)
            mx = random.choice([-3, -2, 2, 3]) if ax_ else 0; my = random.choice([-3, -2, 2, 3]) if ay_ else 0
            dx = px(x[1]) - px(self.side(S, x[0])) + mx if ax_ else 0
            dy = py(y[1]) - py(self.side(S, y[0])) + my if ay_ else 0
            N.drag(gx, gy, gx + dx, gy + dy, steps=60, dwell=0.5); N.W(1.0, 0.4); H.esc()
            got = [self.side(S, x[0]) if x else None, self.side(S, y[0]) if y else None]
            tries.append(dict(mx=mx, my=my, got=got))
            if (not x or abs(got[0] - x[1]) < tol) and (not y or abs(got[1] - y[1]) < tol): return tries
        raise RuntimeError(f"{tag}: move did not snap to x={x} y={y}: {tries}")

    def resize(self, S, sd, target, tag, misses=(-2, 2), tol=1e-3, pad=0):
        """Drag S's middle handle on side sd ('L', 'R', 'T', 'B') until that side snaps onto target. pad: how many
        px outside the side the handle is drawn (PowerPoint pads the frame of a group whose edges are lines). Only the press
        is offset: the side then follows the cursor, and snaps when released within ~6 px of a target (measured)."""
        px, py, tries = self.px, self.py, []
        opp = {"L": "R", "R": "L", "T": "B", "B": "T"}[sd]
        for attempt in range(5):
            H.focus(); S.Select(); time.sleep(0.3)
            other = self.side(S, opp); miss = random.choice(misses)
            if DEBUG:
                from PIL import ImageGrab
                cx, cy = px(S.Left + S.Width / 2), py(self.side(S, sd)) if sd in "TB" else py(S.Top + S.Height / 2)
                ImageGrab.grab((cx - 300, cy - 200, cx + 300, cy + 200)).save(DEBUG + f"/{tag.replace(' ', '_')}_{attempt}.png")
            if sd in "LR":
                yh = py(S.Top + S.Height / 2); o = pad if sd == "R" else -pad
                N.drag(px(self.side(S, sd)) + o, yh, px(target) + miss, yh, steps=60, dwell=0.5)
            else:
                xh = px(S.Left + S.Width / 2); o = pad if sd == "B" else -pad
                N.drag(xh, py(self.side(S, sd)) + o, xh, py(target) + miss, steps=60, dwell=0.5)
            N.W(1.0, 0.4)
            if DEBUG:
                from PIL import ImageGrab
                cx, cy = px(S.Left + S.Width / 2), py(target) if sd in "TB" else py(S.Top + S.Height / 2)
                ImageGrab.grab((cx - 300, cy - 200, cx + 300, cy + 200)).save(DEBUG + f"/{tag.replace(' ', '_')}_{attempt}_after.png")
                self.out.setdefault("debug", []).append(dict(tag=tag, items=[(z.Name, z.Top, z.Height) for z in self.s.Shapes]))
            H.esc()
            if abs(self.side(S, opp) - other) > 1e-3: raise RuntimeError(f"{tag}: the drag moved the shape")
            got = self.side(S, sd); tries.append(dict(miss=miss, got=got))
            if abs(got - target) < tol: return tries
        near = []
        for z in self.s.Shapes:
            for k_, v_ in (("T", z.Top), ("B", z.Top + z.Height), ("M", z.Top + z.Height / 2), ("L", z.Left),
                           ("R", z.Left + z.Width), ("C", z.Left + z.Width / 2)):
                if any(abs(v_ - t_["got"]) < 1.5 for t_ in tries): near.append((z.Name, z.Type, z.Visible, k_, v_))
        self.out.setdefault("snap_fail_debug", {})[tag] = dict(target=target, near=near, S=(S.Left, S.Top, S.Width, S.Height))
        raise RuntimeError(f"{tag}: resize did not snap to {target}: {tries}")


def rect(slide, x, y, w, h, rgb, text=None, label=None, transp=0.0):
    r = slide.Shapes.AddShape(1, x, y, w, h); r.Fill.ForeColor.RGB = rgb; r.Line.Visible = 0
    if transp: r.Fill.Transparency = transp
    if text and label: label(r, text)
    return r


def extract(lab, slide, s2, px, py, parts, live, hi, alpha, beta, vmax, b, U, out, save,
            say=lambda *a, **k: None, label=None, pause=lambda s: None, tmp=None):
    """parts: the COM shapes of the final bake (ungrouped). live: the live chart (hidden while snapping).
    hi: the frozen axis top the targets were stored against; vmax: the final axis top (value 0 at the axis
    line). alpha, beta: Fractions. b: the coefficients (for the check only). U: the unit, in pt."""
    ms = Mouse(slide, px, py, out, save)
    rec = out.setdefault("extract", {})
    hi, vmax = Fraction(hi).limit_denominator(1000), Fraction(vmax).limit_denominator(1000)
    T0 = "5 · Extract the curve"

    # the trendline: the freeform with the most nodes; the gridlines: thin horizontal unfilled lines
    def nn(p):
        try: return p.Nodes.Count
        except Exception: return 0
    trend = max(parts, key=nn)
    lines = []
    for p in parts:
        try: filled = p.Fill.Visible
        except Exception: filled = 0
        if p is not trend and not filled and p.Height < 0.6 and p.Width > 20: lines.append(p)
    wmax = max(p.Width for p in lines); lines = [p for p in lines if p.Width > 0.8 * wmax]
    yc = lambda p: p.Top + p.Height / 2
    base, top = max(yc(p) for p in lines), min(yc(p) for p in lines)
    val = lambda p: vmax * Fraction((base - yc(p)) / (base - top)).limit_denominator(64)
    lo = [p for p in lines if yc(p) > trend.Top + trend.Height + 1]
    up = [p for p in lines if yc(p) < trend.Top - 1]
    g1 = min(lo, key=yc); g2 = max(up, key=yc)
    v1, v2 = val(g1), val(g2)
    trend.Name, g1.Name, g2.Name = "trendline", "grid_lo", "grid_hi"
    hv = (v2 - v1) / (alpha * hi); ha = (hi * (1 + beta) - v1) / (alpha * hi)
    rec.update(v1=str(v1), v2=str(v2), hi=str(hi), vmax=str(vmax), Hv_units=str(hv), hA_units=str(ha),
               n_lines=len(lines), trend_nodes=nn(trend))
    save()

    say(f"{T0}: keep the curve and two gridlines", f"Bake the chart (Copy, Paste Special > Picture (EMF), Ungroup). "
        f"Keep the trendline and the nearest gridlines below and above it, at {v1} and {v2} on the value axis; "
        f"delete the rest. On these, value hi(1 + β) is P = 0 and a rise of α·hi is one unit of P.",
        f"gridlines {v1}, {v2}")
    pause(3)
    live.Visible = 0                                          # the live chart under the bake blocks snapping
    keep = {"trendline", "grid_lo", "grid_hi"}
    for p in parts:
        if p.Name not in keep:
            try: p.Delete()
            except Exception: pass
    trend.Line.Weight = 2.25
    # the hidden live chart still attracts snaps (its top and bottom sides): move the kept pieces rigidly up so
    # that no target below lands near them. Positions play no part; only lengths do.
    dy = (live.Top - 16) - g2.Top
    for p in (trend, g1, g2): p.Top = p.Top + dy
    rec["shift_up"] = dy
    pause(2)

    # 1. vertical: group with the gridlines and stretch the group onto V
    grp = slide.Shapes.Range(["trendline", "grid_lo", "grid_hi"]).Group(); grp.Name = "curve+grid"
    V = rect(slide, grp.Left - 90, grp.Top + 30, 60, hv * U, 0x3A8F3A, f"V\n{hv} u", label)
    say(f"{T0}: stretch vertically", f"Group the trendline with the two gridlines. Rectangle V is (v2 - v1)/(α·hi) = "
        f"{hv} units tall. Snap V's top onto the group's top, then drag the group's bottom handle until it snaps onto "
        f"V's bottom. A rise of α·hi now measures one unit square.", f"V = {float(hv):.4f} u")
    rec["V_top"] = ms.move(V, "V top", y=("T", grp.Top))
    rec["grp_bottom"] = ms.resize(grp, "B", V.Top + V.Height, "group bottom", misses=(-2, -1, 1, 2), pad=8)
    rec["grp_h_over_U"] = grp.Height / U
    pause(2)
    grp.Ungroup(); V.Delete()
    trend, g1, g2 = slide.Shapes("trendline"), slide.Shapes("grid_lo"), slide.Shapes("grid_hi")

    # 2. horizontal: stretch the trendline onto S (2 units)
    S = rect(slide, trend.Left + 25, g2.Top - 40, 2 * U, 24, 0x3A8F3A, "S = 2 u", label)
    say(f"{T0}: stretch horizontally", "The trendline runs from category 1 to category 7, that is s = -1 to 1. "
        "Rectangle S is 2 units wide. Snap S's left side onto the trendline's left end, then drag the trendline's "
        "right handle until it snaps onto S's right side.", "S = 2 u")
    rec["S_left"] = ms.move(S, "S left", x=("L", trend.Left), grab=(30, 4))
    rec["trend_right"] = ms.resize(trend, "R", S.Left + S.Width, "trend right")
    pause(2)
    S.Delete()

    # 3. the axis P = 0: A1, A2 on the lower gridline, from the trendline's left end
    say(f"{T0}: the axis P = 0", f"Rectangles A1 and A2 are 1 unit wide and (hi(1 + β) - v1)/(α·hi) = {ha} units "
        f"tall. Snap A1 onto the lower gridline at the trendline's left end, and A2 next to it. Their top edge is "
        f"P = 0 from s = -1 to 1, and the side between them is s = 0.", f"A = {float(ha):.4f} u")
    gy = g1.Top + g1.Height                     # the lower gridline's bottom edge: the group's bottom, which V fixed
    A1 = rect(slide, trend.Left + 30, gy + 40, U, ha * U, 0x707070, "A1\ns -1 to 0", label, transp=0.35)
    rec["A1"] = ms.move(A1, "A1", x=("L", trend.Left), y=("B", gy))
    A2 = rect(slide, A1.Left + U + 40, gy + 40, U, ha * U, 0x909090, "A2\ns 0 to 1", label, transp=0.35)
    rec["A2"] = ms.move(A2, "A2", x=("L", A1.Left + A1.Width), y=("B", A1.Top + A1.Height))
    trend.ZOrder(0); g1.Delete(); g2.Delete()
    rec["right_end_gap_units"] = (trend.Left + trend.Width - (A2.Left + A2.Width)) / U
    pause(2)

    # 4. square b0 onto the axis at s = 0
    s2.Shapes("b0").Copy(); time.sleep(0.6); sq = slide.Shapes.Paste()(1); sq.Name = "b0 copy"
    sq.Left, sq.Top = A2.Left + U + 60, A1.Top - sq.Height - 30
    pos = s2.Shapes("b0").Fill.ForeColor.RGB == 0xC07000
    say(f"{T0}: check with b0", "Copy square b0 from slide 2 and snap its left side onto s = 0 and its "
        f"{'bottom onto the axis' if pos else 'top onto the axis (b0 < 0)'}. The curve passes through its "
        f"{'top' if pos else 'bottom'}-left corner: P(0) = b0.", "P(0) = b0")
    rec["b0"] = ms.move(sq, "b0", x=("L", A1.Left + A1.Width), y=("B", A1.Top) if pos else ("T", A1.Top), grab=(6, 6))
    trend.ZOrder(0)
    say(f"{T0}: done", "The graph of P(s) = Σ b_i s^i on -1 ≤ s ≤ 1, one unit square per unit on both axes, with "
        "the axis P = 0. Its coefficients came only from the squares.", "graph of P")
    pause(6)

    # check: read the curve back from the saved file, in units of the unit square
    if tmp:
        lab.p.SaveCopyAs(tmp)
        si = slide.SlideIndex
        xml = zipfile.ZipFile(tmp).read(f"ppt/slides/slide{si}.xml").decode()
        sp = next(m.group(0) for m in re.finditer(r"<p:sp>.*?</p:sp>", xml, re.S) if 'name="trendline"' in m.group(0))
        TR = np.vstack([nodes(sb) for sb in _parse_geom(sp)])
        x0, y0 = A1.Left + A1.Width, A1.Top
        s_ = (TR[:, 0] - x0) / U; p_ = (y0 - TR[:, 1]) / U
        o = np.argsort(s_); s_, p_ = s_[o], p_[o]
        P = lambda t: sum(bi * t ** i for i, bi in enumerate(b))
        g = np.linspace(max(-1.0, s_.min()), min(1.0, s_.max()), 400)
        dev = np.interp(g, s_, p_) - np.array([P(t) for t in g])
        rec.update(s_range=[float(s_.min()), float(s_.max())], max_dev_units=float(np.abs(dev).max()),
                   rms_dev_units=float(np.sqrt((dev ** 2).mean())),
                   P0_curve=float(np.interp(0.0, s_, p_)), b0_square=(1 if pos else -1) * sq.Height / U, b0=b[0],
                   P_range=float(max(P(t) for t in g) - min(P(t) for t in g)), saved=tmp)
        rec["curve_su"] = [[float(a), float(c)] for a, c in zip(s_[::3], p_[::3])]
    save()
    return rec
