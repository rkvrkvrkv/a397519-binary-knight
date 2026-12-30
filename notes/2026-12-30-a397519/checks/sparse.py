"""Finite checks for Theorem 15. A spatial test, not a simulator of greed.
The entire low and high guards are explicit. Unknown previous attackers
are taken simultaneously at every site outside the forced exclusions.
"""
from random import Random
from itertools import product
r=Random(397519)
def N(X,d):
    return {i+d for i in X}|{i-d for i in X if i>=d}
def band(p,a,b):
    return set(range(a+((a-p)%2),b+1,2))
def guard(p,i):
    return band(p,max(0,i-12),i+12)
def gap(P):
    S=sorted(P)
    return max(b-a for a,b in zip(S,S[1:]))
def thin(P,p,i,j,g):
    w=g//16
    keep=guard(p,i)|guard(p,j)|guard(p,0)
    cells={}
    for x in P:
        if x>=i:cells.setdefault((x-i)//w,[]).append(x)
    for cell in cells.values():
        for x in (min(cell),max(cell)):
            keep|={x,x+2 if x+2 in P else x-2}
    assert keep<=P
    assert len(keep)<=50+4*len(cells)
    return keep
def audit(P,p,i,j,a):
    assert all(x%2==p and 0<=x<=j+12 for x in P)
    assert guard(p,i)|guard(p,j)|guard(p,0)<=P
    assert P<=N(P,2)
    assert a%2!=p and i+15<=a<=j-15 and a not in N(P,1)
def concept(P,p,i):
    return P|band(p,0,i+12)
def livegaps(P,g):
    s=sorted(P)
    return [(x,y) for x,y in zip(s,s[1:]) if y-x==g]
def drawcase(g):
    i=r.randrange(40,140)
    p=r.randrange(2)
    P=band(p,0,i+r.randrange(14,32))
    miss=[]
    for _ in range(r.randrange(2,8)):
        h=r.choice([g,g,g,g-2,8,6,2*r.randint(3,g//2)])
        x=max(P)+h
        P|=band(p,x,x+r.randrange(2,24))
        if h>=6:miss.append((x-h,x))
    j=max(P)+21
    P|=band(p,max(P),j+12)
    l,u=r.choice(miss)
    a=r.choice([l+3,u-3,l+3+2*r.randint(0,(u-l-6)//2)])
    return P,p,i,j,a
def simulate(g,modes,stats):
    P,p,i,j,a=drawcase(g)
    audit(P,p,i,j,a)
    S=thin(P,p,i,j,g)
    C=concept(S,p,i)
    assert gap(C)<=g
    for x,y in livegaps(C,g):
        assert not any(x<t<y for t in P)
    for k,mode in enumerate(modes):
        audit(S,p,i,j,a)
        # The edit is at a free input. Future U may use every site not
        # excluded by the edited mask X. Extra proper zeros can only help G.
        extra=band(1-p,i+15,j+16)-N(S,1)-N(S,3)
        if k and modes[k-1]=='f':
            assert mode=='m'
            extra=set()
        X=S|{a}|{x for x in extra if r.randrange(7)==0}
        U=set(range(j+20))-N(X,2)
        G=set(range(j+16))-N(U,1)-N(X,2)
        if mode=='z':
            Z=set(range(j+16))-N(X,1)-N(set(range(j,j+18))-N(X,2),2)
            Sn=S|{x for x in N(S,2) if i+6<=x<=j-8 and abs(x-a)>1}
            assert Sn|{a}<=Z
            S=Sn
        else:
            Sn=(N(S,1)-N({a},2))&set(range(j+13))
            assert Sn<=G
            cand=band(p,i+15,j-15)-N(S,2)
            # Ignore all restrictions on the candidates except the mandatory
            # distance-two one and the two guard margins.
            if not cand:
                stats['stopped']+=1
                return
            assert not cand&N(Sn,1)
            S=Sn;p=1-p
            C=concept(S,p,i)
            obstruct={v for x,y in livegaps(C,g) for v in (x+3,y-3)}
            if mode=='m':
                if len(cand)<3:
                    stats['stopped']+=1
                    return
                assert cand-obstruct
                a=r.choice(sorted(cand-obstruct))
            else:
                a=r.choice(sorted((cand&obstruct) or cand))
                if a in obstruct:stats['stall_choice']+=1
        audit(S,p,i,j,a)
        C=concept(S,p,i)
        assert gap(C)<=g and len(livegaps(C,g))<=1
        if k>=2:assert gap(C)<=g-2
        stats[mode]+=1
    # Lower reset. Worst possible Y on sites of parity p is above i+14
    # or clipped by the actual edit. X may use opposite sites above i+14.
    X=S|{a}|((band(1-p,i+15,j+18)-N(S,1)-N(S,3)))
    Y=(band(p,i+15,j+18)|band(1-p,0,j+18))-N(X,2)
    F=set(range(j+16))-N(X,1)-N(Y,2)
    assert C|{a}<=F
    stats['complete']+=1

def high():
    # Fixed target. Every pair of transfers restores parity and the cap.
    for _ in range(1200):
        g=r.choice([112,126,180])
        P,p,i,j,a=drawcase(g)
        b=max(P)+11+2*r.randrange(0,g//2+1)
        S=thin(P,p,i,j,g)
        end=b+2*r.randint(1,24)
        W=band(1-p,b,end)
        for t in range(4):
            start=b-1 if t%2==0 else b
            X=S|W
            G=set(range(end+20))-N(X,2)-N(set(range(end+24))-N(X,2),1)
            S={x for x in N(S,1) if x<=start-11}
            W=band(p,start,end)
            assert S|W<=G
            assert S<=N(S,2) and W<=N(W,2)
            p=1-p
        assert gap(concept(S,p,i))<=g-2 and b-11-max(S)<=g-2

stats=dict.fromkeys(('f','m','z','stall_choice','complete','stopped'),0)
modes=[s for s in product('fmz',repeat=4) if all(b=='m' for a,b in zip(s,s[1:]) if a=='f')]
for g in (102,118,144,210):
    for s in modes:
        for i in range(17):simulate(g,s,stats)
high()
print(len(modes),'branch lists,',len(modes)*4*17,'trials',stats)
print('1200 fixed-start trials')
for k in range(1,39):
    for g in range(100,650,2):
        assert (g+k)*(g-2)**k<=g**(k+1)
print('10450 polynomial inequalities')
print('PASS')
