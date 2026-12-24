"""Predict the import graph of `Pptc/` after `PLAN-file-layout.md`, and draw it.

Run from the `pptc/` folder: `py notes/refactor/depgraph_after.py`. Nothing is moved.

A moved file keeps its imports. A piece of a split file, and every file that now reaches a
split file, imports the modules whose declarations its text mentions. This is a text scan,
not a compile: instances, `simp` sets and some tactic lookups are invisible to it.
"""
import collections
import re
import sys

sys.dont_write_bytecode = True
from depgraph import closure, read_modules, render  # noqa: E402

# Pieces of the split files: new module name -> first line.
SPLITS = {
    "Basic": [
        ("Geometry.Rationals", 1), ("Geometry.Coordinates", 173),
        ("Geometry.Intersections", 283), ("Algebraic.DegreeAtMost6", 425),
        ("Algebraic.DegreeAtMost8", 488), ("Geometry.Bezier", 720),
        ("Algebraic.Polynomials", 838), ("Algebraic.Sextics", 1205),
        ("Algebraic.BezierCeiling", 1466), ("Elementary.Pi", 1660),
        ("Elementary.ExpLog", 1748), ("Elementary.LambertW", 1975),
        ("Geometry.Translation", 2207), ("Elementary.LaplaceLimit", 2228),
        ("Elementary.SineCosine", 2505), ("Elementary.Dottie", 2704),
        ("Elementary.InverseTrig", 2840), ("Geometry.Transforms", 2892),
        ("Elliptic.SecondKind", 3332), ("Elliptic.FirstKind", 3554),
        ("Elliptic.ThirdKind.Complete", 4283),
    ],
    "DegreeSeven": [
        ("Algebraic.DegreeSeven." + n, line) for n, line in [
            ("Companion", 1), ("BringJerrard", 576), ("PowerSums", 952),
            ("HermiteForm", 1230), ("NonSeparable", 2053), ("ConePoint", 2444),
            ("Certificate", 2665), ("StereographicLine", 3297), ("OnePair", 3958)]
    ],
    "TotallyReal.Certificate": [
        ("Algebraic.TotallyReal.Chain." + n, line) for n, line in [
            ("Steps", 1), ("Continuity", 530), ("SignChanges", 1053),
            ("Inputs", 1919), ("StepPolynomials", 2579), ("Density", 3201)]
    ],
    "Gamma": [
        ("Gamma.Thirds", 1), ("Gamma.Quarters", 631), ("Gamma.Twelfths", 986),
        ("Gamma.TwentyFourths", 1120),
    ],
    "ThirdKind": [("Elliptic.ThirdKind.Setup", 1), ("Elliptic.ThirdKind.AboveOne", 397)],
}

# Deleted: `Basic` is split; the others only collect imports, or are an unfinished draft.
DELETED = {"TotallyReal", "Taylor.Main", "ThirdKindCirc"}

RENAMES = {
    "Curves": "Defs.Curves", "TextBox": "Defs.TextBox",
    "Box": "Geometry.BoundingBox", "BoxGraph": "Shapes.BoundingBox.PolynomialGraph",
    "BoxSine": "Shapes.BoundingBox.SineCheck", "Offset": "Shapes.Offset.ParallelCurves",
    "BoxOffset": "Shapes.Offset.BoundingBox", "OffsetInversion.Speed": "Shapes.Offset.Speed",
    "OffsetInversion.Parabola": "Shapes.Offset.ParabolaInversion",
    "OffsetInversion.Projectile": "Elementary.ProjectileAngle",
    "Warp.Bilinear": "Shapes.Warp.Bilinear",
    "Octic.Engine": "Algebraic.Octic.QuarticPowerLaw",
    "Octic.Main": "Algebraic.Octic.AllOctics",
    "TotallyReal.Engines": "Algebraic.TotallyReal.RootExtraction",
    "TotallyReal.Main": "Algebraic.TotallyReal.SepticsAndOctics",
    "Nonic.Nonic": "Algebraic.Nonic.RationalNonics",
    "Solvable.Basic": "Algebraic.Solvable.ComplexNumbers",
    "Solvable.Main": "Algebraic.Solvable.RealRoots",
    "Taylor.Engine": "Algebraic.Trinomial.Roots",
    "Taylor.Statement": "Algebraic.Trinomial.TaylorHypothesis",
    "ThirdKindAll.Main": "Elliptic.ThirdKind.AllModuli",
    "Jacobi": "Elliptic.Jacobi", "JacobiAddition": "Elliptic.JacobiAddition",
    "JacobiHalving": "Elliptic.JacobiHalving", "AGM": "Elliptic.ArithmeticGeometricMean",
    "EllipticFSecondSingular": "Elliptic.SecondSingularValue",
    "GammaFunctional": "Gamma.Functional", "GaussMultiplicationK3": "Gamma.Multiplication3",
    "Level24": "Gamma.Level24", "Level24Alg": "Gamma.Level24Identities",
    "GammaRational": "Gamma.AllRationals",
    "Hypergeometric.Basic": "Hypergeometric.Series",
    "Hypergeometric.Signatures": "Hypergeometric.RamanujanSignatures",
    "Hypergeometric.V7": "Hypergeometric.GoursatQuartic.FormalIdentity",
    "Hypergeometric.V7Eval": "Hypergeometric.GoursatQuartic.Eval",
    "Hypergeometric.V7MobiusEval": "Hypergeometric.GoursatQuartic.MobiusEval",
    "Hypergeometric.V7Real": "Hypergeometric.GoursatQuartic.RealForm",
    "HasseMinkowski.Basic": "HasseMinkowski.QuadraticForms",
    "HasseMinkowski.Main": "HasseMinkowski.Theorem",
}
PREFIXES = [
    ("Octic.", "Algebraic.Octic."), ("TotallyReal.", "Algebraic.TotallyReal."),
    ("Nonic.Nonic", "Algebraic.Nonic."), ("Solvable.", "Algebraic.Solvable."),
    ("Taylor.", "Algebraic.Trinomial."), ("ThirdKindAll.", "Elliptic.ThirdKind."),
    ("GammaRational.", "Gamma.AllRationals."),
]

GROUPS = {
    "": ("Defs and Tactic", "#e9ecef"),
    "Defs": ("Defs and Tactic", "#e9ecef"),
    "Tactic": ("Defs and Tactic", "#e9ecef"),
    "Geometry": ("Geometry", "#ffc9c9"),
    "Shapes": ("Shapes", "#99e9f2"),
    "Elementary": ("Elementary", "#ffec99"),
    "Algebraic": ("Algebraic", "#b2f2bb"),
    "Elliptic": ("Elliptic", "#a5d8ff"),
    "Gamma": ("Gamma", "#fcc2d7"),
    "Hypergeometric": ("Hypergeometric", "#d0bfff"),
    "HasseMinkowski": ("HasseMinkowski", "#ffd8a8"),
}

DECL = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable) )*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s({\[:]+)")
TOKEN = re.compile(r"[^\W\d][\w'₀-₉]*(?:\.[^\W\d][\w'₀-₉]*)*")
TAGGED = re.compile(
    r"@\[pconstructible(?:_cond)?\]\s*(?:theorem|lemma)\s.*?:\s*\n?\s*PConstructible\s+"
    r"\(?\s*([\w.']+)", re.S)


def new_name(old):
    if old in RENAMES:
        return RENAMES[old]
    for before, after in PREFIXES:
        if old.startswith(before):
            return after + old[len(before):]
    return old


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def predict():
    old = read_modules()
    reach = closure(old)
    text = {n: open(m["path"], encoding="utf-8", errors="replace").read().replace("\r", "")
            for n, m in old.items()}
    pieces = {}  # old name -> [new names]
    code = {}  # new name -> source without comments
    lines = {}
    origin = {}
    for name in old:
        if name in DELETED:
            pieces[name] = []
            continue
        if name not in SPLITS:
            pieces[name] = [new_name(name)]
            code[new_name(name)] = strip_comments(text[name])
            lines[new_name(name)] = old[name]["lines"]
            origin[new_name(name)] = name
            continue
        rows = text[name].split("\n")
        cuts = [line for _, line in SPLITS[name]] + [len(rows) + 1]
        pieces[name] = []
        for i, (piece, first) in enumerate(SPLITS[name]):
            chunk = "\n".join(rows[first - 1:cuts[i + 1] - 1])
            pieces[name].append(piece)
            code[piece] = strip_comments(chunk)
            lines[piece] = cuts[i + 1] - first
            origin[piece] = name

    declared = collections.defaultdict(set)  # declaration -> modules
    tagged = []  # (module, head of the constructible expression)
    for module, source in code.items():
        for name in DECL.findall(source):
            declared[name].add(module)
        for head in TAGGED.findall(source):
            if len(head) > 2:
                tagged.append((module, head))

    mods = {}
    for module, source in code.items():
        parent = origin[module]
        split = parent in SPLITS
        visible = {p for dep in reach[parent] for p in pieces[dep]}
        if split:
            visible |= set(pieces[parent][:pieces[parent].index(module)])
        used = set()
        tokens = set(TOKEN.findall(source))
        for token in tokens:
            parts = token.split(".")
            for i in range(len(parts)):
                for j in range(len(parts), i, -1):
                    name = ".".join(parts[i:j])
                    if i and len(name) < 9 and "_" not in name:
                        continue  # a short field or method name, too ambiguous
                    used |= declared.get(name, set()) & visible
        if re.search(r"\bpconstructible\b", source):
            used |= {m for m, head in tagged if m in visible and head in tokens}
        imports = set(used)
        if not split:
            imports |= {pieces[d][0] for d in old[parent]["imports"]
                        if d not in SPLITS and pieces[d]}
        if "PConstructible" in source and "Tactic" in visible:
            imports.add("Tactic")
        reaches_split = split or any(d in SPLITS for d in reach[parent])
        if not reaches_split:
            imports = {p for d in old[parent]["imports"] for p in pieces[d]}
        mods[module] = {"imports": sorted(imports - {module}), "lines": lines[module]}
    return old, mods, origin


def folder(name):
    return name.split(".")[0] if "." in name else "top"


def downstream(mods, name):
    reach = closure(mods)
    return {m for m in mods if name in reach[m]}


def main():
    old, mods, origin = predict()
    marks = {}
    for name in mods:
        parent = origin[name]
        split = parent in SPLITS
        note = f" A piece of {parent}." if split else (
            f" Today: {parent}." if parent != name else "")
        marks[name] = (False, "#212529" if split else None, note)
    render(mods, "depgraph_after", "Pptc after the reorganization (predicted)", GROUPS, marks,
           [("border:2px solid #212529", "split out of a larger file")])

    print(f"today: editing Basic rebuilds {len(downstream(old, 'Basic'))} files")
    for name in ["Geometry.Rationals", "Geometry.Transforms", "Elementary.SineCosine",
                 "Elliptic.SecondKind", "Elliptic.FirstKind", "Elliptic.ThirdKind.Complete"]:
        below = downstream(mods, name)
        print(f"after: editing {name} rebuilds {len(below)}, of them "
              f"{sum(folder(m) == 'Algebraic' for m in below)} in Algebraic")
    reach = closure(mods)
    bad = sorted({(m, d) for m in mods if folder(m) == "Algebraic"
                  for d in reach[m] if folder(d) == "Elliptic"})
    print(f"Algebraic files that depend on Elliptic: {len({m for m, _ in bad})}")
    links = collections.defaultdict(set)
    for name, info in mods.items():
        for dep in info["imports"]:
            if folder(dep) != folder(name):
                links[(folder(name), folder(dep))].add((name, dep))
    for (a, b), pairs in sorted(links.items()):
        if a < b and (b, a) in links:
            print(f"both ways: {a} <-> {b}; e.g. {sorted(pairs)[0]} and {sorted(links[(b, a)])[0]}")
    for name in ["Geometry.Rationals", "Geometry.Bezier", "Geometry.Transforms",
                 "Shapes.Offset.ParallelCurves", "Elementary.LaplaceLimit", "Gamma.Thirds",
                 "Algebraic.DegreeSeven.Companion", "Elliptic.ThirdKind.Setup"]:
        print(f"  {name} <- {mods[name]['imports']}")


if __name__ == "__main__":
    main()
