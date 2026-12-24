"""Draw the import graph of Pptc/ as a leveled, top-down diagram.

Run from the `pptc/` folder: `py notes/refactor/depgraph.py`. Needs Graphviz `dot`.
Writes `notes/refactor/depgraph.html` (interactive) and `depgraph.png`.
`Scratch/` is left out. An import that is already implied by a longer chain is not drawn.
"""
import json
import pathlib
import re
import shutil
import subprocess

OUT = pathlib.Path("notes/refactor")
DOT = shutil.which("dot") or r"C:\Program Files\Graphviz\bin\dot.exe"

# Folder -> (legend name, fill colour)
GROUPS = {
    "": ("top level", "#e9ecef"),
    "Tactic": ("top level", "#e9ecef"),
    "Warp": ("top level", "#e9ecef"),
    "HasseMinkowski": ("HasseMinkowski", "#ffd8a8"),
    "Hypergeometric": ("Hypergeometric", "#d0bfff"),
    "GammaRational": ("GammaRational", "#fcc2d7"),
    "TotallyReal": ("TotallyReal", "#b2f2bb"),
    "Octic": ("Octic", "#96f2d7"),
    "Nonic": ("Nonic", "#99e9f2"),
    "Solvable": ("Solvable", "#d8f5a2"),
    "Taylor": ("Taylor", "#ffec99"),
    "ThirdKindAll": ("ThirdKindAll", "#a5d8ff"),
    "OffsetInversion": ("OffsetInversion", "#ffc9c9"),
}


def read_modules():
    mods = {}
    for path in sorted(pathlib.Path("Pptc").rglob("*.lean")):
        if "Scratch" in path.parts:
            continue
        name = ".".join(path.with_suffix("").parts[1:])
        text = path.read_text(encoding="utf-8", errors="replace")
        imports = re.findall(r"(?m)^(?:public )?import Pptc\.(\S+)", text)
        mods[name] = {"imports": imports, "lines": text.count("\n"), "path": path.as_posix()}
    for info in mods.values():
        info["imports"] = [i for i in info["imports"] if i in mods]
    return mods


def closure(mods):
    memo = {}

    def below(name):
        if name not in memo:
            memo[name] = set()
            for dep in mods[name]["imports"]:
                memo[name] |= {dep} | below(dep)
        return memo[name]

    for name in mods:
        below(name)
    return memo


def built_by_default(mods):
    root = pathlib.Path("Pptc.lean").read_text(encoding="utf-8")
    todo = re.findall(r"(?m)^import Pptc\.(\S+)", root)
    seen = set()
    while todo:
        name = todo.pop()
        if name in mods and name not in seen:
            seen.add(name)
            todo += mods[name]["imports"]
    return seen


def uncommitted():
    out = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=all", "--", "Pptc"], text=True
    )
    return {line[3:].strip().strip('"') for line in out.splitlines()}


def render(mods, out_name, title, groups, marks, mark_keys):
    """Draw `mods` to `out_name`.html/.png.

    `mods` maps a module name to its `imports` and `lines`. `marks[name]` is a triple
    (dashed, border colour or None, note); `mark_keys` lists (CSS style, label) for the legend.
    """
    deps = closure(mods)
    level = {}

    def depth(name):
        if name not in level:
            level[name] = 1 + max((depth(d) for d in mods[name]["imports"]), default=-1)
        return level[name]

    for name in mods:
        depth(name)

    edges = []
    for name, info in mods.items():
        for dep in info["imports"]:
            if not any(dep in deps[other] for other in info["imports"] if other != dep):
                edges.append((dep, name))

    src = [
        "digraph pptc {",
        'graph [rankdir=TB, nodesep=0.12, ranksep=0.55, splines=true, bgcolor="white",',
        '       newrank=true, outputorder=edgesfirst];',
        'node [shape=box, style="rounded,filled", fontname="Segoe UI", fontsize=11,',
        '      margin="0.08,0.04", height=0.4, color="#495057"];',
        'edge [color="#adb5bd", arrowsize=0.5, penwidth=0.8];',
    ]
    for name in mods:
        folder, _, short = name.rpartition(".")
        fill = groups.get(folder.split(".")[0], ("", "#e9ecef"))[1]
        label = f'<<FONT POINT-SIZE="8" COLOR="#495057">{folder}</FONT><BR/>{short}>' \
            if folder else f'"{short}"'
        dashed, border, _note = marks[name]
        style = "rounded,filled" + (",dashed" if dashed else "")
        extra = f', color="{border}", penwidth=2.5' if border else ""
        src.append(f'"{name}" [label={label}, fillcolor="{fill}", style="{style}"{extra}];')
    for lv in range(max(level.values()) + 1):
        row = " ".join(f'"{n}";' for n in mods if level[n] == lv)
        src.append(f'"L{lv}" [label="level {lv}", shape=plaintext, style="", fontcolor="#868e96"];')
        src.append(f'{{ rank=same; "L{lv}"; {row} }}')
        if lv:
            src.append(f'"L{lv - 1}" -> "L{lv}" [style=invis, weight=100];')
    src += [f'"{a}" -> "{b}";' for a, b in edges]
    src.append("}")
    graph = "\n".join(src).encode("utf-8")

    svg = subprocess.run([DOT, "-Tsvg"], input=graph, capture_output=True, check=True).stdout
    svg = svg.decode("utf-8")
    svg = svg[svg.index("<svg"):]
    subprocess.run(
        [DOT, "-Tpng", "-Gdpi=80", "-o", str(OUT / f"{out_name}.png")], input=graph, check=True
    )

    info = {
        n: {"imports": m["imports"], "lines": m["lines"], "note": marks[n][2]}
        for n, m in mods.items()
    }
    legend = "".join(
        f'<span class="key"><i style="background:{colour}"></i>{label}</span>'
        for label, colour in dict.fromkeys(groups.values())
    )
    legend += "".join(
        f'<span class="key"><i style="background:#fff;{css}"></i>{label}</span>'
        for css, label in mark_keys
    )
    page = TEMPLATE.replace("__SVG__", svg).replace("__LEGEND__", legend)
    page = page.replace("__DATA__", json.dumps(info)).replace("__TITLE__", title)
    page = page.replace("__COUNT__", f"{len(mods)} files, {max(level.values()) + 1} levels")
    (OUT / f"{out_name}.html").write_text(page, encoding="utf-8")

    wide = max(sum(1 for n in mods if level[n] == lv) for lv in set(level.values()))
    print(f"{out_name}: {len(mods)} modules, {sum(len(m['imports']) for m in mods.values())} "
          f"imports, {len(edges)} drawn, {max(level.values()) + 1} levels, widest level {wide}")


def main():
    mods = read_modules()
    built = built_by_default(mods)
    dirty = uncommitted()
    marks = {}
    for name, info in mods.items():
        changed = info["path"] in dirty
        note = ("" if name in built else " Not in the default build.") + \
            (" Has uncommitted changes." if changed else "")
        marks[name] = (name not in built, "#e03131" if changed else None, note)
    groups = {k: v for k, v in GROUPS.items()}
    render(mods, "depgraph", "Pptc import graph", groups, marks,
           [("border-style:dashed", "not in default build"),
            ("border:2px solid #e03131", "uncommitted")])


TEMPLATE = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<style>
  body { margin:0; font:13px "Segoe UI",sans-serif; color:#212529; background:#fff;
         display:flex; flex-direction:column; height:100vh; }
  header { padding:8px 12px; border-bottom:1px solid #dee2e6; }
  header b { font-size:15px; margin-right:8px; }
  .key { display:inline-block; margin:2px 10px 2px 0; white-space:nowrap; }
  .key i { display:inline-block; width:11px; height:11px; margin-right:4px;
           border:1px solid #495057; vertical-align:-1px; }
  input, button { font:inherit; padding:2px 8px; }
  #info { margin-top:4px; min-height:2.6em; }
  #view { flex:1; overflow:auto; cursor:grab; }
  #view svg { display:block; }
  .node { cursor:pointer; }
  .dim { opacity:.12; }
  .edge.up path, .edge.up polygon { stroke:#1971c2; stroke-width:2; }
  .edge.up polygon { fill:#1971c2; }
  .edge.down path, .edge.down polygon { stroke:#e8590c; stroke-width:2; }
  .edge.down polygon { fill:#e8590c; }
</style></head><body>
<header>
  <b>__TITLE__</b> __COUNT__. Each file sits below everything it imports.
  <input id="q" placeholder="find a file" list="names"><datalist id="names"></datalist>
  <button id="out">&minus;</button><button id="in">+</button><button id="fit">fit</button>
  <div>__LEGEND__
  </div>
  <div id="info">Hover a file to trace it. Click to keep it selected.</div>
</header>
<div id="view">__SVG__</div>
<script>
const data = __DATA__;
const view = document.getElementById("view"), svg = view.querySelector("svg");
const nodes = {}, edges = [];
svg.querySelectorAll("g.node").forEach(g => {
  const n = g.querySelector("title").textContent; if (n in data) nodes[n] = g; });
svg.querySelectorAll("g.edge").forEach(g => {
  const [a, b] = g.querySelector("title").textContent.split("->");
  if (a in data && b in data) edges.push([a, b, g]); else g.querySelector("title").remove(); });
const users = {};
for (const n in data) users[n] = [];
for (const n in data) data[n].imports.forEach(d => users[d].push(n));
function walk(start, next) {
  const seen = new Set(), todo = [start];
  while (todo.length) for (const m of next(todo.pop())) if (!seen.has(m)) {
    seen.add(m); todo.push(m); }
  return seen;
}
let pinned = null;
function show(n) {
  const info = document.getElementById("info");
  const up = n ? walk(n, m => data[m].imports) : null;
  const down = n ? walk(n, m => users[m]) : null;
  for (const m in nodes) nodes[m].classList.toggle("dim", !!n && m !== n && !up.has(m) && !down.has(m));
  for (const [a, b, g] of edges) {
    const isUp = !!n && up.has(a) && (b === n || up.has(b));
    const isDown = !!n && down.has(b) && (a === n || down.has(a));
    g.classList.toggle("up", isUp); g.classList.toggle("down", isDown);
    g.classList.toggle("dim", !!n && !isUp && !isDown);
  }
  info.textContent = n
    ? `${n}: ${data[n].lines} lines. Builds on ${up.size} files (blue); ${down.size} files build on it (orange).`
      + ` Imports: ${data[n].imports.join(", ") || "none"}.`
      + data[n].note
    : "Hover a file to trace it. Click to keep it selected.";
}
for (const n in nodes) {
  nodes[n].addEventListener("mouseenter", () => { if (!pinned) show(n); });
  nodes[n].addEventListener("mouseleave", () => { if (!pinned) show(null); });
  nodes[n].addEventListener("click", e => { e.stopPropagation(); pinned = n; show(n); });
  const o = document.createElement("option"); o.value = n; document.getElementById("names").append(o);
}
let drag = null, moved = false;
view.addEventListener("mousedown", e => {
  drag = [e.clientX, e.clientY, view.scrollLeft, view.scrollTop]; moved = false; });
addEventListener("mousemove", e => {
  if (!drag) return;
  const dx = e.clientX - drag[0], dy = e.clientY - drag[1];
  if (Math.abs(dx) + Math.abs(dy) > 4) moved = true;
  view.scrollLeft = drag[2] - dx; view.scrollTop = drag[3] - dy; });
addEventListener("mouseup", () => drag = null);
view.addEventListener("click", () => { if (!moved) { pinned = null; show(null); } });
const box = svg.viewBox.baseVal;
let zoom = 1, manual = false;
function setZoom(z) {
  zoom = Math.min(3, Math.max(0.1, z));
  svg.setAttribute("width", box.width * zoom); svg.setAttribute("height", box.height * zoom);
}
function fit() { setZoom((view.clientWidth - 20) / box.width); }
document.getElementById("in").onclick = () => { manual = true; setZoom(zoom * 1.25); };
document.getElementById("out").onclick = () => { manual = true; setZoom(zoom / 1.25); };
document.getElementById("fit").onclick = () => { manual = false; fit(); };
document.getElementById("q").addEventListener("change", e => {
  const n = e.target.value; if (!(n in nodes)) return;
  manual = true; pinned = n; show(n); setZoom(Math.max(zoom, 1));
  nodes[n].scrollIntoView({block: "center", inline: "center"});
});
addEventListener("resize", () => { if (!manual) fit(); });
fit();
</script></body></html>
"""

if __name__ == "__main__":
    main()
