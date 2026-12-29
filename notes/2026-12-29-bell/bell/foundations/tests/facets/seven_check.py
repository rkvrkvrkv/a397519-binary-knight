"""Reproduce the two-row and four-row enumerations for seven answers per row."""
from collections import Counter
from itertools import permutations, product, combinations
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory
import sys

def require(test):
    if not test:
        raise RuntimeError('unexpected data in seven-answer enumeration')

# Check the local conditions again on each returned pair.
def validate(rows):
    n=len(rows[0])
    require(n in (9,10))
    for row in rows:
        require(row[:2]==[3,15] and len(set(row))==n)
        require(all(2<=m.bit_count()<=4 for m in row))
    profiles=[[{x for x in range(n) if row[x]>>c&1} for c in range(7)] for row in rows]
    for F in profiles:
        require(all(not a<=b for a,b in permutations(F,2)))
    seen=set()
    for x,y in combinations(range(n),2):
        inc=[(r[x]&r[y]) in (r[x],r[y]) for r in rows]
        require(inc[0]==inc[1])
        if inc[0]:
            require(not (seen&{x,y}))
            seen.update((x,y))
            require(all((r[x]^r[y]).bit_count()==2 for r in rows))
    for h in range(2):
        i=1-h
        for c in range(7):
            for x in set(range(n))-profiles[h][c]:
                def possible(a):
                    overlap=profiles[h][c]&profiles[i][a]
                    return x in profiles[i][a] and all(
                        rows[t][x]&~rows[t][d]==0 for t in (h,i) for d in overlap)
                require(any(possible(a) for a in range(7)))

# Relabel the two, two and three answers independently within each row.
maps=[]
for A,B,C in product(permutations((1,2)),permutations((4,8)),permutations((16,32,64))):
    p=(*A,*B,*C)
    maps.append(tuple(sum(x for i,x in enumerate(p) if m>>i&1) for m in range(128)))

def canonical(rows):
    X,Y=rows
    first=min(tuple(sorted(f[x] for x in X)) for f in maps)
    def seconds():
        for f in maps:
            indices=sorted(range(len(X)),key=lambda j:f[X[j]])
            if tuple(f[X[j]] for j in indices)!=first:
                continue
            for g in maps:
                yield tuple(g[Y[j]] for j in indices)
    return first,min(seconds())

def main():
    directory=Path(__file__).resolve().parent
    with TemporaryDirectory() as td:
        tmp=Path(td)
        for src in ('seven_pairs','seven_merge'):
            flags=['-fsanitize=undefined,bounds','-fno-sanitize-recover=all'] if '--sanitize' in sys.argv else []
            check_call(['g++','-std=c++17','-O3','-Wall','-Wextra','-pedantic',*flags,
                        str(directory/(src+'.cpp')),'-o',str(tmp/src)])
        pairs=check_output([str(tmp/'seven_pairs')],text=True).splitlines()
        count=Counter()
        classes=set()
        for line in pairs:
            s=list(map(int,line.split()))
            rows=s[::2],s[1::2]
            validate(rows)
            count[len(rows[0])]+=1
            classes.add(canonical(rows))
        reduced=Counter(len(x) for x,y in classes)
        print('two rows, raw counts',dict(sorted(count.items())),flush=True)
        print('two rows, distinct classes',dict(sorted(reduced.items())),flush=True)
        require(count=={9:640,10:32} and reduced=={9:56,10:3})
        input_data=''.join(' '.join(map(str,(len(x),*x,*y)))+'\n' for x,y in sorted(classes))
        out=check_output([str(tmp/'seven_merge')],input=input_data,text=True)
        print(out,end='')
        require(out.splitlines()==[
            '9 labels: 15805440 alignments, 810108 compatible comparisons, 0 survivors',
            '10 labels: 362880 alignments, 41952 compatible comparisons, 0 survivors'])
if __name__=='__main__':
    main()

