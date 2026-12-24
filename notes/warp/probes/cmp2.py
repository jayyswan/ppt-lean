"""Compare F5 full runs (reference-line version): calibration, per-clamp state, stored values, accuracy, audit."""
import json, sys
for f in sys.argv[1:]:
    d = json.load(open(f)); cal = d.get("cal") or {}
    snaps = [(s[-1].get("onto") or ["move"])[0] for s in cal.get("snaps", {}).values()]
    print(f"\n{f}: RP={d['ref']['RP']:.3f} m={cal.get('m')} G={cal.get('G')} K={cal.get('K')} snaps={snaps}")
    for c in d["clamps"]:
        print(f"   {c['tag']:4s} L={c['L']:.3f} graph={c['graph']} CA={c['CA']} IW={c['IW']} stored={round(c['stored'], 3)}"
              f" push={c.get('push_jit')}@{c.get('push_press')} bar={c.get('bar_jit')}")
    st = [round(c["stored"], 3) for c in d["clamps"] if c["tag"] != "cal"]
    hi = d.get("axis_t", [0, 150])[1]
    if len(st) == 7: print("   stored_t - T:", [round((s / hi - 1 - d["beta"]) / d["alpha"] - t, 3) for s, t in zip(st, d["targets"])])
    e = d.get("extract") or {}
    if e: print(f"   extract max {e.get('max_dev_units', 0):.4f} rms {e.get('rms_dev_units', 0):.4f} P0 {e.get('P0_curve', 0):.4f} b0 {e.get('b0_square', 0):.4f}")
    a = d.get("audit")
    if a:
        print("   audit push:", sorted({(tuple(p["graph"]), p["CA"], p["IW"], p["chart_left_moved"]) for p in a["push"]}), len(a["push"]))
        print("   audit drag:", sorted({(round(x["stored"], 3), x["changed"]) for x in a["drag"]}), len(a["drag"]))
