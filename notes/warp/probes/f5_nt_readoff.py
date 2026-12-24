"""Read the baked sextic off the saved final slide of probe_f5_nt_full.py (no PowerPoint needed).

The trendline of a clustered column chart runs through the category centres, which with three series are the
middle (West) columns, not the East columns. Values are read as ratios only: V/hi_t of a height h is
h * K, with K from the East bars measured in the frozen-axis bake (length / IW_t) and in the final bake
(height). t = (V/hi_t - 1 - BETA) / ALPHA undoes the affine map used to place the targets.

Usage: py f5_nt_readoff.py <saved warplab_*.pptx> [run json, default f5_nt_full.json] -> <run>_readoff.json
(probe_f5_nt_full.py also calls readoff() itself at the end of a run.)
"""
import json, re, sys, zipfile
import numpy as np
from warplab import _parse_geom, nodes

E_, W_ = "156082", "E97132"                       # East, West fills (series Interior.Color as RGB)


def _shapes(xml):
    out = []
    for m in re.finditer(r"<p:sp>.*?</p:sp>", xml, re.S):
        sp = m.group(0)
        nm = re.search(r'name="([^"]+)"', sp).group(1)
        if not nm.startswith("P"): continue
        off = re.search(r'<a:off x="(-?\d+)" y="(-?\d+)"', sp); ext = re.search(r'<a:ext cx="(\d+)" cy="(\d+)"', sp)
        if not off: continue
        x, y, w, h = (int(v) / 12700 for v in (*off.groups(), *ext.groups()))
        sppr = re.search(r"<p:spPr[^>]*>(.*?)(<a:ln\b|</p:spPr>)", sp, re.S)
        fill = re.search(r'<a:solidFill><a:srgbClr val="([0-9A-Fa-f]{6})"', sppr.group(1)) if sppr else None
        geo = None
        if "<a:custGeom>" in sp:
            subs = _parse_geom(sp)
            if subs: geo = np.vstack([nodes(sb) for sb in subs])
        out.append(dict(name=nm, x=x, y=y, w=w, h=h, fill=fill.group(1).upper() if fill else None, geo=geo))
    return out


def readoff(slide_path, d, level=4.0, target=None):
    """d: the run record (alpha, beta, IW_t_bake, bakes.t_frozen.east, targets). target: optional callable
    t(x) to compare the baked curve with over x in [1, 7]."""
    ALPHA, BETA, T = d["alpha"], d["beta"], d["targets"]
    xml = zipfile.ZipFile(slide_path).read("ppt/slides/slide1.xml").decode()
    shapes = _shapes(xml)
    cols = [s for s in shapes if s["fill"] in (E_, W_) and s["w"] > 3 and s["h"] > 3]
    base = max(s["y"] + s["h"] for s in cols); cols = [s for s in cols if abs(s["y"] + s["h"] - base) < 1.5]
    east = sorted([s for s in cols if s["fill"] == E_], key=lambda s: s["x"])
    west = sorted([s for s in cols if s["fill"] == W_], key=lambda s: s["x"])
    assert len(east) == 7 and len(west) == 4, (len(east), len(west))
    wc = np.array([s["x"] + s["w"] / 2 for s in west])
    kx, bx = np.polyfit(np.arange(1, 5), wc, 1)            # category centre = West (middle) column
    TR = max((s for s in shapes if s["geo"] is not None), key=lambda s: len(s["geo"]))["geo"]
    IWt = d["IW_t_bake"]; Lt = d["bakes"]["t_frozen"]["east"]; Hf = [s["h"] for s in east]
    K = float(np.mean([(Lt[k] / IWt) / Hf[k] for k in range(7)]))
    to_t = lambda yy: (((base - yy) * K) - 1 - BETA) / ALPHA
    xs = (TR[:, 0] - bx) / kx; ts = np.array([to_t(v) for v in TR[:, 1]])
    o = np.argsort(xs); xs, ts = xs[o], ts[o]
    res = dict(K=K, category_spacing=kx, n_nodes=len(TR), trend_x_range=(float(xs.min()), float(xs.max())),
               curve_at_nodes=[float(np.interp(k, xs, ts)) for k in range(1, 8)],
               columns_t=[to_t(base - h) for h in Hf], level=level,
               baked_crossings=[x0 + (level - t0) * (x1 - x0) / (t1 - t0)
                                for x0, t0, x1, t1 in zip(xs[:-1], ts[:-1], xs[1:], ts[1:])
                                if (t0 - level) * (t1 - level) <= 0 and t0 != t1])
    if target is not None:
        g = np.linspace(max(1.0, xs.min()), min(7.0, xs.max()), 400)
        dev = np.interp(g, xs, ts) - np.array([target(x) for x in g])
        res.update(max_dev_vs_target=float(np.abs(dev).max()), rms_dev_vs_target=float(np.sqrt((dev ** 2).mean())),
                   target_range=float(max(T) - min(T)))
        res["curve_xy"] = [[float(a), float(b)] for a, b in zip(xs[::2], ts[::2])]
    return res


if __name__ == "__main__":
    RUN = sys.argv[2] if len(sys.argv) > 2 else "f5_nt_full.json"
    d = json.load(open(RUN))
    out = readoff(sys.argv[1], d)
    out.update(stored_t=d["stored_t"], targets=d["targets"], stored_crossings=d.get("stored_crossings"),
               exact_crossings=d.get("exact_crossings"))
    json.dump(out, open("f5_nt_readoff.json" if RUN == "f5_nt_full.json" else RUN.replace(".json", "_readoff.json"), "w"),
              indent=1)
    T = d["targets"]
    print("k  target   stored-t  column-t  curve-at-k")
    for k in range(7):
        print(f"{k+1}  {T[k]:.4f}  {d['stored_t'][k]:.4f}  {out['columns_t'][k]:.4f}  {out['curve_at_nodes'][k]:.4f}")
    print("crossing:", out["baked_crossings"], "stored interpolant", d.get("stored_crossings"), "exact", d.get("exact_crossings"))
