# Summarise CT_row_census2_out.txt with the strict criterion of CT_row_census.py:
# low-weight (<= 8) generators reach the codimension, none of weight 2, and the nonlinear ones are
# either a single hypersurface or a weight-3 cubic plus one more.
import ast, sys, collections
rows = []
for line in open(sys.argv[1] if len(sys.argv) > 1 else 'CT_row_census2_out.txt'):
    if "{'dimR'" not in line: continue
    i = line.index(" {'dimR'")
    tag, rest = line[:i].replace(' ', ''), line[i + 1:]
    res = ast.literal_eval(rest[:rest.rindex('}') + 1])
    rows.append((tag, res))
dims = collections.Counter(r['dimR'] for _, r in rows)
print('rows of degree 9:', len(rows), ' dim histogram:', dict(sorted(dims.items())))
def strict(res):
    out = []
    for ch in ('t', 'u'):
        g = res.get(ch)
        if g is None: continue
        codim = 9 - res['dimR']
        low = {w: n for w, n in g.items() if w <= 8}
        nlow = sum(low.values()); lin = low.get(1, 0); nonlin = nlow - lin
        if nlow >= codim and 2 not in low and (nonlin == 1 or (nonlin == 2 and low.get(3, 0) >= 1)):
            out.append(ch)
    return out
print('\nrows with dim R >= 6:')
seen = collections.OrderedDict()
for tag, r in rows:
    if r['dimR'] >= 6:
        key = (tag.split(':')[0], r['dimR'], str({c: r.get(c) for c in ('t', 'u')}))
        seen.setdefault(key, []).append(tag)
for (base, dm, gens), tags in seen.items():
    fl = strict(dict(dimR=dm, **{c: v for c, v in ast.literal_eval(gens).items() if v is not None}))
    print(' %-22s dim %d gens %s  [%d variants]%s' % (base, dm, gens, len(tags), '  STRICT-CANDIDATE ' + ','.join(fl) if fl else ''))
errs = [l.strip() for l in open(sys.argv[1] if len(sys.argv) > 1 else 'CT_row_census2_out.txt') if 'ERROR' in l or 'nodiv' in l or 'degen' in l]
print('\nerrors / degenerate:', len(errs))
for e in errs[:20]: print(' ', e[:160])
