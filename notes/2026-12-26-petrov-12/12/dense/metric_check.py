"""Independent integer-only verification. Pass parameter 4, 5, 6 or 8 and path to the certificate."""
from itertools import combinations
import sys
def assert_that(c):
    if not c:raise ValueError("invalid proof")
def verify(h,path):
    n={4:6,5:7,6:7,8:8}[h]
    small=h<=5
    extra=set(range(h,n))
    radii=[17]*h+[5]*(n-h)
    with open(path,encoding='ascii') as f:
        triples=[frozenset(t) for t in combinations(range(n),3) if not small or len(set(t)&extra)<=1]
        letters=[]
        for w in [2,3]:
            for size in range(2*w-1,w-1,-1):
                for a in combinations(range(n),size):
                    if small and (len(set(a)&extra)>1 or (set(a)&extra and (w==2 or size>h))):continue
                    letters.append((frozenset(a),w,(12 if w==2 else 21)-7*(size-w)))
        letters.sort(key=lambda t:(t[1],-len(t[0]),sum(1<<j for j in t[0])))
        def one(B):
            if len(B)!=1:return 0
            return radii[next(iter(B))]
        bans={}
        for A in letters:
            X,w,c=A
            bans[A]=set()
            for B in letters:
                Y,v,d=B
                if max(one(X-Y)+one(Y-X),one(X&Y))>c+d:
                    bans[A].add(B)
        opts=[[Q for Q in letters if len(T&Q[0])>=Q[1] and (not small or not (Q[0]&extra)-T)] for T in triples]
        seen=0;leaves=0
        def replay(used,forbidden):
            nonlocal seen,leaves
            row=list(map(int,next(f).split()))
            seen+=1
            if row[0]==1:
                leaves+=1
                assert_that(len(row)==n+1+len(used) and min(row)>=0)
                weights=row[1:-n]
                rho=row[-n:]+[0]
                for i,j in combinations(range(n+1),2):
                    distance=sum(z for z,(T,_,_) in zip(weights,used) if (i in T)!=(j in T))
                    assert_that(distance>=rho[i]+rho[j])
                assert_that(sum(z*C[2] for z,C in zip(weights,used))<sum(a*b for a,b in zip(rho,radii)))
                return
            assert_that(len(row)==2 and row[0]==0 and 0<=row[1]<len(triples))
            T=triples[row[1]]
            assert_that(all(len(X&T)<w or (small and (X&extra)-T) for X,w,_ in used))
            labels=[(radii[i],i in T)+tuple(i in s for s,_,_ in used) for i in range(n)]
            classes=set()
            for A in opts[row[1]]:
                if A in forbidden:continue
                key=(A[1],tuple(sorted(labels[i] for i in A[0])))
                if key in classes:continue
                classes.add(key)
                replay(used+[A],forbidden|bans[A])
        replay([],set())
        assert_that(not f.read().strip())
        print('PASS n =',n,'nodes =',seen,'metric leaves =',leaves)
if __name__=="__main__":verify(int(sys.argv[1]),sys.argv[2])


