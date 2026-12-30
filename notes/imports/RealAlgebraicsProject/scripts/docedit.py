# docedit.py: shared helpers for editing the project docs (replaces the per-session editNNN.py scripts,
# which were deleted on Dec 6, 2026). Usage in a session's throwaway edit script (do NOT upload that script):
#     import sys; sys.path.insert(0, '.')            # docedit.py copied from /mnt/project/scripts_docedit.py
#     from docedit import load, rep, ins_before, after_line, archive_sections
#     summ = load('claude/Condensed summary - plan and progress.md')
# Every edit checks that its anchor occurs exactly the expected number of times and stops otherwise.
# Pitfall: an anchor that also occurs inside the edit script's own source text can match the wrong place
# when the script edits itself or its inputs; build such anchors by concatenation.
import re
import sys

MIRROR = '/mnt/project/'


def load(path):
    """Read a project doc from the read-only mirror. The mirror name replaces every character other than
    letters, digits, '.' and '-' by '_' ('claude/Start here.md' -> /mnt/project/claude_Start_here.md)."""
    return open(MIRROR + re.sub(r'[^A-Za-z0-9.\-]', '_', path), encoding='utf-8').read()


def _need(s, anchor, count=1):
    n = s.count(anchor)
    if n != count:
        sys.exit('anchor count %d != %d for: %r' % (n, count, anchor[:80]))


def rep(s, old, new, count=1):
    """Replace old by new; old must occur exactly `count` times."""
    _need(s, old, count)
    return s.replace(old, new)


def ins_before(s, anchor, text):
    """Insert text immediately before the unique anchor."""
    _need(s, anchor)
    i = s.find(anchor)
    return s[:i] + text + s[i:]


def after_line(s, anchor, text):
    """Insert text at the end of the line containing the unique anchor (start text with '\\n' for a new line)."""
    _need(s, anchor)
    e = s.find('\n', s.find(anchor))
    if e < 0:
        e = len(s)
    return s[:e] + text + s[e:]


def archive_sections(summ, first, stop, title, preamble):
    """Cut the text from heading `first` up to heading `stop` out of the summary.
    Returns (new_summary, archive_text). Example (every even session n):
        summ, arch = archive_sections(summ, '## 0cf. Session 107', '## 1. The goal, the facts and the repo tools',
                                      'Sessions 107-108 results (frozen)', 'Frozen <date>, at the end of session 108: ...')
    """
    _need(summ, first)
    _need(summ, stop)
    a, b = summ.find(first), summ.find(stop)
    if not a < b:
        sys.exit('section order wrong: %r before %r' % (first[:40], stop[:40]))
    moved = summ[a:b]
    return summ[:a] + summ[b:], '# ' + title + '\n\n' + preamble + '\n\n' + moved.rstrip('\n') + '\n'


def save(name, text, before=None):
    """Write a local copy for upload with project_write(local_path=...); print the size change."""
    open(name, 'w', encoding='utf-8').write(text)
    print(name, '' if before is None else '%d ->' % len(before), len(text))
