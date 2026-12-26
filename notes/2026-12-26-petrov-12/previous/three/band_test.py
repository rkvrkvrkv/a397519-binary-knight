"""Regression test. Build all short words, then try right-to-left repairs."""
from functools import lru_cache
from collections import Counter
from pathlib import Path
import sys
import local_check as chk


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


state = {'O':(0,0), 'A':(0,3), 'B':(2,2), 'C':(3,0), 'D':(1,1)}
cols = {'OA':(0,1,2), 'AB':(-1,0,2), 'AC':(-1,0,1), 'BA':(-2,-1,2),
        'BB':(-2,0,2), 'BC':(-2,0,1), 'CB':(-2,1,2), 'CD':(-2,-1,1),
        'CO':(-2,-1,0), 'DA':(-1,1,2), 'DD':(-1,0,1)}
called = Counter()


def check_mutations():
    lines = Path(__file__).with_name('local.cert').read_text().splitlines()
    tests = [
        (lines[:4]+lines[5:], 'root not proved'),
        (lines[:4]+['14 37 41 146 148 0 1']+lines[5:], 'uncovered pairing'),
        (lines[:1]+lines[2:], 'uncovered pairing'),
        (lines[:1]+lines, 'unexpected game'),
        ([lines[0], '-14 49 56 133 134 0 2']+lines[2:], 'bad columns'),
        ([lines[0], '13 49 56 133 134 0 2']+lines[2:], 'changed margins'),
    ]
    for wrong,reason in tests:
        try:
            chk.check(wrong)
        except ValueError as exc:
            check(reason in str(exc), reason, exc)
        else:
            raise AssertionError(('accepted damaged certificate',reason))


def check_transitions():
    # Enumerate before applying the three hand-proved exclusions.
    from itertools import combinations
    names = {v:k for k,v in state.items()}
    raw = {}
    for k,(p,q) in state.items():
        old = [2]*p+[1]*q+[0]*3
        for where in combinations(range(len(old)),3):
            if where[0] != 0:
                continue
            new = [h+(i in where) for i,h in enumerate(old)]
            if sorted(new, reverse=True) != new:
                continue
            st = (new.count(2),new.count(1))
            name = names.get(st,str(st))
            key = k+name
            check(key not in raw,key)
            raw[key] = tuple(i-(2*p+q)//3 for i in where)
    check(raw == {**cols, 'A(1, 4)':(-1,2,3), 'B(1, 4)':(-2,2,3),
                  'BD':(-2,-1,0)}, raw)
    # If the suffixes of two columns of height 2 are interchanged,
    # test directly whether the following row can come first.
    for code in ('ABD','BBD','CBD','CBA'):
        left = raw[code[:2]]
        right = tuple(1+i for i in raw[code[1:]])
        if code != 'ABD':
            p,q = state[code[0]]
            check(p>=2 and left[0]+1 == right[0], code)
            right = (left[0],)+right[1:]
        check(right < left, code, left, right)


@lru_cache(maxsize=None)
def terminal_representatives(kind, second):
    # For each possible left interface retain one arbitrary legal completion.
    board = chk.root(kind, second)
    n = len(board)
    inside = set(range(n))
    out = {}
    def go(x, prefix):
        if x == n:
            if not chk.can_finish(prefix, kind, board):
                return
            if 0 in prefix[0]:
                tag = ('loop', 1 in prefix[0])
            else:
                h, = (prefix[0] & inside) - {1}
                f, = (prefix[1] & inside) - {0}
                tag = ('open', f==1, f==h, f in prefix[f], h in prefix[f])
            out[tag] = tuple(frozenset(s & inside) for s in prefix)
            return
        from itertools import combinations
        must = (board[x] - inside) | {i for i in range(x) if x in prefix[i]}
        if len(must) <= 3:
            for add in combinations(range(x, n), 3-len(must)):
                go(x+1, prefix+[must | set(add)])
    go(0, [])
    check(out, kind, second)
    return list(out.values())


def sweep(M, blocks):
    if not blocks:
        check(all(j in M[i] for j in range(len(M)) for i in M[j]), M)
        called['finished'] += 1
        return
    a, typ = blocks[-1]
    b,c,d = a+1,a+2,a+3
    def exchange(i, j, x, y):
        m = M[:]
        check(x in m[i] - m[j] and y in m[j] - m[i], typ, x, y)
        m[i] = m[i] ^ {x,y}
        m[j] = m[j] ^ {x,y}
        sweep(m, blocks[:-1])
    if typ == 'BA':
        check({a,b} <= M[a] and {c,d} <= M[b], typ, M)
        for x in (a,b):
            exchange(a,b,x,c)
        return
    if typ == 'CB' and c in M[c]:
        check({a,d} <= M[b] and {b,c} <= M[c], typ, M)
        for y in (b,c):
            exchange(b,c,a,y)
        return
    P, = M[a] - {a,c}
    Q, = M[b] - {a,d}
    check(P <= Q < a, P, Q, a)
    second = 5 if P == Q else 6
    loc = [a,b,c,d]
    if typ == 'CBBA':
        e = a+4
        loc.append(e)
        if e not in M[e]:
            kind = 2
        else:
            kind = int((e+1) not in M[e])
    else:
        check(typ == 'CB' and c not in M[c] and d in M[c], typ, M)
        h, = M[c] - {b,d}
        f, = M[d] - {b,c}
        check(f>=d and h>d, h, f)
        if f == d:
            kind = 8
        else:
            loc.append(f)
            if f == h:
                kind = 3 if f in M[f] else 4
            elif h in M[f]:
                kind = 5 if f in M[f] else 6
            else:
                check(f in M[f], typ, M, f, h)
                kind = 7
    called[kind, second] += 1
    # Match the complete local incidence pattern, including all external names.
    from itertools import permutations
    indices = set(loc)
    earlier = {5:P, second:Q}
    original = chk.root(kind, second)
    later = sorted({x for j in loc for x in M[j] if x not in indices and x not in [P,Q]})
    check(all(x>d for x in later), later, d)
    labels = sorted(set.union(*(set(s) for s in original)) & {7,8,9})
    check(len(labels)==len(later), labels, later)
    for trial in permutations(later):
        mp = {**dict(enumerate(loc)), **earlier, **dict(zip(labels, trial))}
        if all({mp[x] for x in original[i]}==M[j] for i,j in enumerate(loc)):
            break
    else:
        raise AssertionError((kind, second, M, loc))
    for local in terminal_representatives(kind, second):
        out = M[:]
        for i,j in enumerate(loc):
            out[j] = (M[j]-indices) | {loc[t] for t in local[i]}
        sweep(out, blocks[:-1])


def test(w):
    n = len(w)-1
    M = [set() for _ in range(n)]
    s = []
    for i in range(n):
        step = w[i:i+2]
        s.append({'CB':1, 'BA':-1}.get(step,0))
        for t in cols[step]:
            check(0 <= i+t < n, w, i)
            M[i+t].add(i)
        check((sum(len(x)==2 for x in M), sum(len(x)==1 for x in M))==state[w[i+1]], w)
    check(all(len(x)==3 for x in M), w)
    for i in range(n-1):
        check((i in M[i+1])-(i+1 in M[i]) == s[i]+s[i+1], w)
    for i in range(n-2):
        check((i in M[i+2])-(i+2 in M[i]) == -s[i+1], w)
    blocks = []
    i = 0
    while i<n:
        if w[i:i+4]=='CBBA':
            blocks.append((i-1,'CBBA'))
            i+=3
        else:
            if s[i]:
                blocks.append((i-1,w[i:i+2]))
            i+=1
    sweep(M, blocks)
    called['words'] += 1


def gen(w, n):
    if w[-1]=='O' and len(w)>1:
        test(w)
    if len(w)<=n:
        for x in state:
            if w[-1]+x in cols and w[-2:]+x!='CBA':
                gen(w+x,n)


if __name__ == '__main__':
    check_mutations()
    check_transitions()
    gen('O', int(sys.argv[1]) if len(sys.argv)>1 else 12)
    print('PASS words, branches, game types',called['words'],called['finished'],
          len([k for k in called if isinstance(k, tuple)]))

