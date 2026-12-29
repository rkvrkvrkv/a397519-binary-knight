"""Small independent checks for the balanced elimination lemma.
Every tested lift is solved by directly enumerating a rectangular submatrix.
The lift argument for unrestricted finite sizes is in the main report.
"""
from functools import lru_cache
from itertools import product,combinations
from random import Random

def insist(ok,*detail):
    if not ok: raise AssertionError(detail)

def minimal(A,out,n):
    # Every balanced proper nonempty subset must have too many outgoing arcs.
    r=len(out)
    for k in range(1,r):
        for left in combinations(range(r),k):
            for right in combinations(range(r),k):
                total = n*k - sum(A[i][j] for i in left for j in right)
                if 16*total<=7*n: return False
    return True

def vectors(bound,t):
    result={}
    for selected in product(*(range(v+1) for v in bound)):
        remain=tuple(t-x for x in selected)
        result.setdefault(sum(selected),[]).append(remain)
    return result

def solve(A,rows,cols):
    @lru_cache(None)
    def search(i,need):
        if i==len(rows):return not any(need)
        def fill(j,rem,suffix):
            if rem<0:return False
            if j+1==len(cols):
                if rem>min(A[i][j],need[j]):return False
                return search(i+1,suffix+(need[j]-rem,))
            for x in range(min(A[i][j],need[j],rem)+1):
                if fill(j+1,rem-x,suffix+(need[j]-x,)):return True
            return False
        return fill(0,rows[i],())
    return search(0,cols)

def main():
    rng=Random(13909)
    graphs=checks=0
    for n in range(4,17):
        H=7*n//16
        for r in range(1,5):
            for trial in range(7):
                h=rng.randint(0,H)
                out=[0]*r; inc=[0]*r
                for _ in range(h):
                    inc[rng.randrange(r)]+=1
                    out[rng.randrange(r)]+=1
                A=[[0]*r for _ in range(r)]
                stock=[i for i in range(r) for _ in range(n-out[i])]
                rng.shuffle(stock)
                for j in range(r):
                    for _ in range(n-inc[j]):A[stock.pop()][j]+=1
                insist(not stock)
                if not minimal(A,out,n):continue
                graphs+=1
                for t in range(n-9*n//16,9*n//16+1):
                    C=vectors(inc,t)
                    for e,rs in vectors(out,t).items():
                        for rows,cols in product(rs,C[e]):
                            insist(solve(A,rows,cols),A,rows,cols)
                            checks+=1
    print('PASS minimal balanced parts',graphs,'boundary patterns',checks)
    # Dropping the minimum-by-inclusion hypothesis can break arbitrary pairing.
    # n=8, H=3, t=4. Two disjoint 7-edge components. The missing
    # outgoing and incoming incidences are selected at opposite components.
    A=[[7,0],[0,7]]
    insist(not minimal(A,[1,1],8))
    insist(not solve(A,(3,4),(4,3)))
    print('PASS nonminimal counterexample detected')

if __name__=='__main__':main()

