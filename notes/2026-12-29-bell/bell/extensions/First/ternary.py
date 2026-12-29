#!/usr/bin/env python3
"""Bell-Ternary rational probability generator, exact checks and optional matrix replay.
No dependence on optimizer software.  Run without -O.  Default mode needs only Python.
"""
import argparse, itertools, json
from fractions import Fraction as Q
from math import sqrt
if not __debug__:
    raise RuntimeError("Enable assertions")
I=range(3)
cells=list(itertools.product(I,I,I,I))
words=list(itertools.product(I,repeat=3))
starts={
    'sign':(((0,2,3),(0,1,3),(0,2,3)),4,(1,0,1)),
    'rigid':(((0,1,2),(0,2,3),(0,2,3)),1,(1,0,0)),
    'local':(((0,2,3),(0,1,3),(0,2,3)),4,(2,1,0))}
def initial(mode,d=0):
    if mode=='scale':
        h=Q(1,d)
        w=((0,1+h,2+2*h),(0,2+h,3+2*h),(0,1+h,2+2*h))
        return w,3+2*h,(0,2,0)
    return starts[mode]
def seed(args):
    w,L,t=args
    m=[[int(t[i]==a) for a in I] for i in I]
    G={(i,a,j,c):Q(m[i][a]*m[j][c]) for i,a,j,c in cells}
    return w,L,1,m,G
def params(w,L):
    ll=sum(row[2] for row in w)-L
    return tuple((0,ll-v,ll-v+u) for _,u,v in w),ll
def step(state):
    w,L,d,m,G=state
    ww,ll=params(w,L)
    assert all(0<u<v<ll for _,u,v in ww)
    dd=2*d-sum(r[2] for r in m)
    mm=[[dd-r[0]-r[1],r[0],r[1]] for r in m]
    for r in mm: assert min(r)>=0 and sum(r)==dd
    z=[[Q(w[i][2]-w[i][a],ww[i][a+1]) for a in [0,1]] for i in I]
    H={}
    for i,j in itertools.product(I,I):
        if i==j:
            for a,c in itertools.product(I,I):
                H[i,a,i,c]=Q(mm[i][a] if a==c else 0)
            continue
        for a,c in itertools.product(range(2),repeat=2):
            H[i,a+1,j,c+1]=z[i][a]*z[j][c]*G[i,a,j,c]
        for a in (1,2):
            H[i,a,j,0]=mm[i][a]-sum(H[i,a,j,c] for c in (1,2))
            H[i,0,j,a]=mm[j][a]-sum(H[i,c,j,a] for c in (1,2))
        H[i,0,j,0]=mm[i][0]-sum(H[i,0,j,c] for c in (1,2))
    return ww,ll,dd,mm,H
def verify(state,mode,n):
    w,L,d,m,G=state
    assert min(G.values())>=0 and len(G)==81
    for i,a,j,c in cells:
        assert G[i,a,j,c]==G[j,c,i,a]
        if i==j: assert G[i,a,j,c]==(m[i][a] if a==c else 0)
    for i,a in itertools.product(I,I):
        for j in I:
            assert sum(G[i,a,j,c] for c in I)==m[i][a]
        assert sum(w[j][c]*G[i,a,j,c] for j in I for c in I)==L*m[i][a]
    assert sum(w[i][a]*m[i][a] for i in I for a in I)==d*L
    if mode!='rigid':
        c=(2*n-1)%3
        assert m[1][c]=={'sign':(n-1)//3,'scale':(n-2)//3,'local':1}[mode]
        assert d=={'sign':n,'scale':n-1,'local':1}[mode]
    else: assert d==n
    return max(v.denominator.bit_length() for v in G.values())
def build(mode,n):
    S=seed(initial(mode,n-1))
    steps={'sign':2*n-2,'local':2*n-2,'scale':2*n-4,'rigid':n-1}
    for _ in range(steps[mode]): S=step(S)
    verify(S,mode,n)
    return S
def deterministic(state,mode,n):
    w,L,d,m,G=state
    b=max(row[2] for row in w)
    K=4*(n-1)**2
    best=None
    for x,y in itertools.product(words,repeat=2):
        X=sum(w[i][x[i]] for i in I)-L
        Y=sum(w[i][y[i]] for i in I)-L
        M=2*sum(x[i]!=y[i] for i in I)
        F=X*Y+5*b*b*M
        c=(2*n-1)%3
        cost=F if mode=='rigid' else 2*K*F-3*((x[1]!=c)+(y[1]!=c))
        best=cost if best is None else min(best,cost)
    if mode=='rigid': assert best>0
    else: assert best==0
    return best


def matrix_replay(mode,n):
    import numpy as np
    w,L,t=initial(mode,n-1)
    S=seed((w,L,t))
    R=[[np.ones((1,int(t[i]==a))) for a in I] for i in I]
    steps={'sign':2*n-2,'local':2*n-2,'scale':2*n-4,'rigid':n-1}
    worst=0
    def check(err):
        nonlocal worst
        worst=max(worst,float(np.max(np.abs(err),initial=0)))
        assert worst<1e-8, (mode,n,worst)
    for k in range(steps[mode]+1):
        w,L,d,m,G=S
        P=[[M@M.T for M in row] for row in R]
        for i in I:
            Z=np.hstack(R[i])
            assert Z.shape==(d,d)
            check(Z.T@Z-np.eye(d))
        check(sum(float(w[i][a])*P[i][a] for i in I for a in I)-float(L)*np.eye(d))
        for i,a,j,c in cells:
            check(np.sum(P[i][a]*P[j][c])-float(G[i,a,j,c]))
        if k==steps[mode]: break
        S=step(S)
        ww,ll,dd,mm,H=S
        blocks=[(i,a) for i in I for a in (0,1)]
        V=np.hstack([R[i][a]*sqrt(float((w[i][2]-w[i][a])/ll)) for i,a in blocks])
        check(V@V.T-np.eye(d))
        comp=np.linalg.qr(V.T,mode='complete')[0][:,d:].T
        assert comp.shape==(dd,V.shape[1])
        rr=[[None]*3 for _ in I]
        index=0
        for i,a in blocks:
            k0=m[i][a]
            rr[i][a+1]=comp[:,index:index+k0]*sqrt(float(ll/ww[i][a+1]))
            index+=k0
        for i in I:
            block=np.hstack(rr[i][1:])
            rr[i][0]=np.linalg.qr(block,mode='complete')[0][:,block.shape[1]:]
        R=rr
    return worst
def write(n,path):
    out={}
    for mode in ('sign','local','scale','rigid'):
        w,L,d,m,G=build(mode,n)
        lam=L if mode!='scale' else L+Q(1,d)
        reward=1-Q(m[1][(2*n-1)%3],d)
        penalty=(L-lam)**2
        item=dict(dim=d,weights=w,scalar=int(lam),penalty=str(penalty),marginal_counts=m,
                  joint=[[[[str(G[i,a,j,c]/d) for c in I] for a in I] for j in I] for i in I])
        if mode!='rigid':
            item['reward']=str(reward)
            item['sign_score']=str(3*reward/(4*(n-1)**2)-penalty)
        out[mode]=item
    with open(path,'w') as f: json.dump({'n':n,'indexing':'joint[inputA][inputB][outA][outB] indexed from 0',**out},f,indent=2,default=str)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through',type=int,default=128)
    p.add_argument('--matrices',type=int,default=0,help='NumPy comparison through this n')
    p.add_argument('--example',type=int)
    p.add_argument('--output',default='ternary-example.json')
    args=p.parse_args()
    if args.example:
        assert args.example>=2
        write(args.example,args.output)
        return
    states={k:seed(initial(k)) for k in starts}
    bits=0; tested=0; worst=0.; cases=0
    for n in range(2,args.through+1):
        for mode in starts:
            steps=1 if mode=='rigid' else 2
            for _ in range(steps): states[mode]=step(states[mode])
            bits=max(bits,verify(states[mode],mode,n));cases+=1
        if n<=50 or n in (64,128,256,512,1024,2048,args.through):
            w,L,d,m,G=build('scale',n)
            assert w==states['sign'][0] and L+Q(1,d)==states['sign'][1]
            cases+=1
        if n<=50 or n in (64,128,256,512,1024,2048,args.through):
            for mode in ('sign','rigid'):
                deterministic(states[mode],mode,n)
                tested+=729
        if n<=args.matrices:
            for mode in ('sign','rigid','local','scale'):
                worst=max(worst,matrix_replay(mode,n))
        if n<6 or n in (10,20,50,100,200,500,1000,args.through):
            print('n',n,'sign lambda',states['sign'][1],'rigid lambda',states['rigid'][1],'largest denominator bits',bits,flush=True)
    print('PASS. Rational realizations checked:',cases,'deterministic pairs:',tested)
    if args.matrices>=2:
        print('Numerical matrix comparison through',min(args.matrices,args.through),'max abs residual',worst)
if __name__=='__main__': main()

