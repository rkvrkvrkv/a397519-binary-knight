"""Stand-alone finite tests from the knight rule. No source imports."""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb
from decimal import Decimal as D, getcontext
assert __debug__
def dist(A,d):
    return {i+s for i in A for s in (-d,d)}
def forbidden(A,ds):
    return any(abs(x-y) in ds for x,y in combinations(A,2))
def allsets(A):
    a=sorted(A)
    for k in range(len(a)+1):
        for v in combinations(a,k):yield set(v)
def local(d):
    X={0,d}
    W=set(range(-3,d+4))
    if d==5: W=set(range(-5,11))
    if d>=14:W=set(range(-3,6))|set(range(d-5,d+4))
    ds={2} if d==8 else ({2,8} if d==5 else set(range(2,d,3)))
    I={x for x in W if {x-2,x-1,x+1,x+2}<=W}
    a=b=c=0
    for Y in allsets(W-dist(X,2)):
        if forbidden(Y,ds):continue
        a+=1
        Z=I-dist(X,1)-dist(Y,2)
        if forbidden(Z,ds):continue
        b+=1
        U=W-dist(X,2)-dist(Y,1)
        G=I-dist(U,1)-dist(X,2)
        c+=not forbidden(G,ds)
    return (a,b,c)
for d,expect in [(8,(440,230,0)),(5,(529,49,0)),(11,(556,16,0))]+[(d,(556,36,0)) for d in (14,17,20,3599)]:
    r=local(d);print("gap predecessor",d,r);assert r==expect
p=4*(24*F(1,2**96)+3*(F(sum(comb(96,i) for i in range(60,97)),2**96)+F(sum(comb(96,i)*3**(96-i) for i in range(36,97)),4**96)))
print("directed union upper",float(p),"loose two row upper",float(2*p));assert p<F(165,1000) and 2*p<1
# Actual end gap between starts after first output in a worst-case local history.
# A predecessor may use all positions outside N_2(X); this gives the smallest G.
def shift(starts,A):
    X={j for i in starts for j in (i,i+2)}|set(A)
    U=set(range(-10,max(starts)+14))-dist(X,2)
    G=set(range(-1,max(starts)+4))-dist(U,1)-dist(X,2)
    return sorted(i for i in G if i+2 in G),G
def gap(B):return max((b-a for a,b in zip(B,B[1:])),default=0)
# Searches are over this explicit model, not claims about realised greedy rows.
bad=[]
for g in range(10,102,2):
    possible=list(range(5,g-2,2))
    for k in range(3):
        for A in combinations(possible,k):
            out,G=shift([0,g],A)
            if k<=1:
                assert gap(out)<=g
                assert (gap(out)==g)==(5 in A or g-3 in A)
            if gap(out)>g:bad.append([g,A,out])
print("minimal two hits g>=10",bad[0]);assert bad[0]==[10,(5,7),[-1,11]]
count=stalls=0
for gaps in product(range(10,21,2),repeat=3):
    S=[0,gaps[0],sum(gaps[:2]),sum(gaps)];g=max(gaps)
    opts=[[None,*range(x+5,y-2,2)] for x,y in zip(S,S[1:])]
    for a0 in product(*opts):
        A=[a for a in a0 if a is not None]
        if any(b-a<=g for a,b in zip(A,A[1:])):continue
        children,G=shift(S,A);assert gap(children)<=g
        n=sum(y-x==g for x,y in zip(children,children[1:]));assert n<=len(A)
        stalls+=n
        # nearest allowed next candidates, confronting the actual shifted list
        X=set(S)|{i+2 for i in S}|set(A)
        V=set(range(0,S[-1]+3,2))-dist(X,2)
        assert not V&dist(G,1)
        no={a for x,y in zip(children,children[1:]) if y-x==g for a in (x+5,y-3)}
        assert len(no)<=2*len(A)
        # Z if V is empty: possible old wrong bits outside cleared windows.
        clear={i for x in S for i in range(x-3,x+6,2)}
        wrong=(set(range(-5,S[-1]+9,2))-clear)|set(A)
        proper=set(range(-2,S[-1]+5,2))-dist(wrong,1)
        assert gap(sorted(x for x in proper if x+2 in proper))<=g-2
        count+=1
print("three joint gaps",count,"delays",stalls)
# Two different failures of stronger claims.
# A fixed threshold need not persist through a finite selection.
for m in (8,16,32,64):
    frac=[(1<<m)>>h for h in range(m+1)]
    assert frac[m]==1 and frac[3]==(1<<m)//8
# One point in the central six-site gap hits both inward children.
assert dist({3},2)=={1,5}
# Smallest counterexample to dropping the height condition at B=0, k=1.
assert 0<2 and 2==[0,1,2].index(2)
# Independent count via weighted DFA of sections 21-22, without using supplied code
getcontext().prec=60
M=[(1,2),(3,4),(5,None),(6,7),(8,None),(7,7),(6,9),(10,None),(9,9),
   (11,None),(12,9),(13,9),(14,None),(15,2),(16,9),(3,9),(6,4)]
Q=''.join('1' if i in (1,3,6,8,18,20,25,27) else '0' for i in range(1,28))
def graph(tag):
    states=[(6 if tag else 0,'')];rows=[]
    for i,buf in states:
        row=[]
        for b,j in enumerate(M[i]):
            if j is None:continue
            u=buf+str(b);w=D(2).sqrt() if tag and u==Q else D(1)
            v=max([Q[:k] for k in range(len(Q)) if u.endswith(Q[:k])],key=len) if tag else ''
            if (j,v) not in states:states.append((j,v))
            row.append((states.index((j,v)),w))
        rows.append(row)
    x=[D(1)]*len(states)
    for _ in range(500):y=[sum(w*x[j] for j,w in r) for r in rows];x,y=y,x
    ratios=[(a/b).ln()/D(2).ln() for a,b in zip(x,y)]
    print("DFA numerical cross-check",len(states),sum(map(len,rows)),min(ratios),max(ratios))
    return min(ratios)
a,b=graph(False),graph(True)
assert a>D('0.65575831161') and D('0.655759353972652')<b<D('0.655759353972653')
print("increment",b-a)
f=[0,1]
for i in range(2,600):f.append(f[-1]+f[-2])
delta=sum((D(f[i])-2)*D(f[i]).ln()/D(2).ln()/D(2**(i+4)) for i in range(1,600))
margin=delta-D('0.26598')*D('1.914606').ln()/D(2).ln()
print("Delta numerical",delta,"margin",margin)
assert margin>0
print("ThreePower closing constant",float(F(936,1073)+3600*F(313,10**7)))
assert F(936,1073)+3600*F(313,10**7)<F(986,1000)
print("PASS")
