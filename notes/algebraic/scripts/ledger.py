"""List, read and check the ledger, which keeps one small file per entry.

Run from anywhere in the repository (`py` on Windows, `python3` elsewhere):

    ledger.py list [SECTION] [WORDS...]   one line per entry: path and title
    ledger.py show SECTION [WORDS...]     the entries joined into one document
    ledger.py build                       every section, to ledger/_combined/ (git-ignored)
    ledger.py check                       file names, headings, links, stray entries (exit 1)

Sections: index, log, claims, retractions, ideas, questions, front4.
WORDS keep only the entries that contain all of them (case-insensitive).
The combined views are never committed: a shared generated file would bring back the
merge conflicts that the directories avoid.
"""
import os
import pathlib
import re
import sys

LEDGER = pathlib.Path(__file__).resolve().parents[1] / "ledger"
REPO = LEDGER.parents[2]
SECTIONS = {
    "index": "INDEX",
    "log": "LOG",
    "claims": "CLAIMS",
    "retractions": "CLAIMS/retractions",
    "ideas": "IDEAS",
    "questions": "IDEAS/questions",
    "front4": "FRONTS/trinomial-and-PRC",
}
# These pages are fixed. Entries belong in the directory next to each of them.
POINTERS = ["INDEX.md", "CLAIMS.md", "IDEAS.md", "LOG/2026-12.md", "LOG/2027-01.md",
            "FRONTS/trinomial-and-PRC.md"]
DATE = r"\d{4}-\d{2}-\d{2}"
DATED = {"log", "front4"}
LINK = re.compile(r"\]\(([^)\s]+)\)")
INDEX_LIMIT = 10_000


def entries(section):
    """Files of a section. Dated ones come first in date order; within a day, migrated
    entries keep the order of the old file."""
    def key(path):
        date = re.match(DATE, path.name)
        origin = re.search(r"<!-- migrated from (\S+) line (\d+) -->", path.read_text(encoding="utf-8"))
        old = (origin[1], int(origin[2])) if origin else ("~", 0)
        return (date[0] if date else "~", old if date else ("", 0), path.name)
    pointers = {LEDGER / name for name in POINTERS}
    return sorted((p for p in (LEDGER / SECTIONS[section]).glob("*.md") if p not in pointers), key=key)


def select(section, words):
    return [p for p in entries(section)
            if all(w.lower() in p.read_text(encoding="utf-8").lower() for w in words)]


def title(path):
    return path.read_text(encoding="utf-8").split("\n", 1)[0].lstrip("# ")


def relative(path):
    return path.relative_to(REPO).as_posix()


def combined(section, paths, folder):
    """Join entries, with headings one level down and links valid from `folder`."""
    out = [f"# Combined view: {section} ({len(paths)} entries). Generated, do not edit.", ""]
    for path in paths:
        def move(match):
            target, mark, anchor = match[1].partition("#")
            if not target or re.match(r"[a-z]+:", target):
                return match[0]
            moved = os.path.relpath((path.parent / target).resolve(), folder)
            return "](" + moved.replace(os.sep, "/") + mark + anchor + ")"
        text = LINK.sub(move, path.read_text(encoding="utf-8").strip())
        out += [re.sub(r"^#", "##", text, flags=re.M), "", f"*File: `{relative(path)}`*", ""]
    return "\n".join(out)


def check():
    problems = []
    for section in SECTIONS:
        for path in entries(section):
            text, where = path.read_text(encoding="utf-8"), relative(path)
            if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*\.md", path.name):
                problems.append(f"{where}: name must be lower-case words joined by hyphens")
            if section in DATED and not re.match(DATE + "-[a-z0-9]", path.name):
                problems.append(f"{where}: name must start with YYYY-MM-DD-")
            if not text.startswith("# "):
                problems.append(f"{where}: first line must be a '# ' title")
            if re.search(r"^(<{7}|>{7}) ", text, re.M):
                problems.append(f"{where}: merge conflict marker")
    for name in POINTERS:
        text = (LEDGER / name).read_text(encoding="utf-8")
        # Front 4 keeps its older numbered list, whose dated items are indented.
        if re.search(rf"^(#+ |[*-] \*\*|\*\*){DATE}", text, re.M) and "trinomial" not in name:
            problems.append(f"{relative(LEDGER / name)}: dated entry; put it in a file of its own")
        if "trinomial" in name and re.search(rf"^### {DATE}", text, re.M):
            problems.append(f"{relative(LEDGER / name)}: dated entry; put it in trinomial-and-PRC/")
    for path in [p for s in SECTIONS for p in entries(s)] + [LEDGER / n for n in POINTERS]:
        for target in LINK.findall(path.read_text(encoding="utf-8")):
            target = target.partition("#")[0]
            if target and not re.match(r"[a-z]+:", target) and not (path.parent / target).exists():
                problems.append(f"{relative(path)}: broken link {target}")
    size = sum(len(p.read_bytes()) for p in entries("index"))
    if size > INDEX_LIMIT:
        problems.append(f"INDEX/ holds {size} bytes; shorten it below {INDEX_LIMIT}")
    return problems


def main(args):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    command, rest = (args[0], args[1:]) if args else ("", [])
    if command == "list" and (not rest or rest[0] in SECTIONS):
        for section in rest[:1] or SECTIONS:
            for path in select(section, rest[1:]):
                print(f"{relative(path)}  {title(path)}")
    elif command == "show" and rest and rest[0] in SECTIONS:
        print(combined(rest[0], select(rest[0], rest[1:]), pathlib.Path.cwd()))
    elif command == "build":
        folder = LEDGER / "_combined"
        folder.mkdir(exist_ok=True)
        for section in SECTIONS:
            target = folder / f"{section}.md"
            target.write_text(combined(section, entries(section), folder), encoding="utf-8")
            print(relative(target))
    elif command == "check":
        problems = check()
        print("\n".join(problems) or "ledger ok")
        return 1 if problems else 0
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except BrokenPipeError:  # output cut short, e.g. by `| head`
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
