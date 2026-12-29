"""Recompute the signed CHSH score and trial overlap by density matrices.
Independent of all v9 arithmetic code. Requires SymPy. Supply the v9/lower
directory as first argument or run from the project root.
"""
import json
from itertools import product
from pathlib import Path
import sys
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")
src = Path(sys.argv[1]) if len(sys.argv)>1 else Path('v9/lower')
I = sp.eye(2)
P = [sp.Matrix([[0,1],[1,0]]), sp.diag(1,-1), sp.Matrix([[0,-sp.I],[sp.I,0]])]
Y = P[2]
R = sp.sqrt(2)/2
K = sp.kronecker_product
def H(i,j):
    return (-1)**(i*j)
def trig(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))
def simplify(X):
    return X.applyfunc(sp.expand)
def sum2(seq):
    return sum(seq, sp.zeros(2))
def sum4(seq):
    return sum(seq, sp.zeros(4))
bits = range(2)
pairs = list(product(bits, repeat=2))
T = (sp.eye(4)+K(Y,Y)+sum4(R*H(i,j)*K(P[i],P[j]) for i,j in pairs))/4
def check_density(rho):
    assert rho.is_hermitian and rho.trace()==1
    assert simplify(rho*rho-rho) == sp.zeros(rho.rows)
def check_between(val,lo,hi):
    # Every final expression is rational plus a rational multiple of sqrt(2).
    val = sp.expand(val)
    b = val.coeff(sp.sqrt(2))
    a = val-b*sp.sqrt(2)
    assert a.is_Rational and b.is_Rational
    for A,B in ((a-sp.Rational(lo),b),(sp.Rational(hi)-a,-b)):
        if B==0:
            assert A>0
        elif B>0:
            assert A>=0 or A*A<2*B*B
        else:
            assert A>0 and A*A>2*B*B
def run(proposal):
    name = 'proposal' if proposal else 'witness'
    params = json.loads((src/(name+'.json')).read_text())['params']
    p,b,m1,m2,r1,r2,z1,z2,v1,v2,n,n2 = (sp.Rational(y,10**12) for y in params)
    m,r,z,v = (m1,m2),(r1,r2),(z1,z2),(v1,v2)
    q = 1-p-m1*(1+n+r1)-m2*(1+r2)
    assert n2==0 and min(p,b,m1,m2,r1,r2,n,q)>0
    x = sp.Rational('.98614')
    deph = sp.sqrt(1-x*x)
    center = 'c'
    def obs(key,i):
        if key==center:
            return R*(P[0]+(-1)**i*P[1])
        if key[0]=='f':
            _,k,eps = key
            return sp.Matrix([[eps*H(k,i)]])
        a,j = key
        co,si = trig(v[a])
        if j: co,si=si,co
        return co*P[0]+(-1)**i*si*P[1]
    def kraus_numerator(key,side):
        if not proposal or key==center or key[0]!=0:
            return I,1
        _,j = key
        h = sp.Rational('.14')*(j if side==0 else -R)
        u = I+sp.I*((-1)**j)*h*P[j]
        assert simplify(u.H*u)==(1+h*h)*I
        return u,1+h*h
    def output(key,side,rho):
        if key[0]=='f':
            _,k,eps=key
            t=(I+eps*x*P[k]+deph*Y)/2
            check_density(t)
            return t
        u,w=kraus_numerator(key,side)
        return simplify(u*rho*u.H/w)
    atoms=[]
    def add(w,a,c,rho,parts=None):
        check_density(rho)
        if parts is not None:
            assert K(*parts)==rho
            out=K(output(a,0,parts[0]), output(c,1,parts[1]))
        else:
            u,nu=kraus_numerator(a,0)
            v0,nv=kraus_numerator(c,1)
            k=K(u,v0)
            out=simplify(k*rho*k.H/(nu*nv))
        score=sum(H(i,j)*(K(obs(a,i),obs(c,j))*rho).trace() for i,j in pairs)
        overlap=(T*out).trace()
        atoms.append((w,sp.expand(score),sp.expand(overlap)))
    add(b,center,center,T)
    unit = sp.eye(1)
    for k,eps in product(bits,(1,-1)):
        f=('f',k,eps)
        for j in bits:
            add(p/8,f,('f',j,eps*H(k,j)),unit,(unit,unit))
        rho=(I+eps*R*(P[0]+H(k,1)*P[1]))/2
        add(q/8,f,center,rho,(unit,rho))
        add(q/8,center,f,rho,(rho,unit))
        for a,j in pairs:
            co,si=trig(z[a])
            rho=(I+eps*(co*H(k,j)*P[j]+si*H(k,1-j)*P[1-j]))/2
            add(m[a]/16,f,(a,j),rho,(unit,rho))
            add(m[a]/16,(a,j),f,rho,(rho,unit))
    for a,j in pairs:
        add(m[a]*r[a]/4,(a,j),center,T)
        add(m[a]*r[a]/4,center,(a,j),T)
    for j,k in pairs:
        joint=(sp.eye(4)+H(j,k)*K(P[j],P[k])-H(1-j,1-k)*K(P[1-j],P[1-k])-K(Y,Y))/4
        add(m1*n/4,(0,j),(0,k),joint)
    assert len(atoms)==61 and sum(w for w,_,_ in atoms)==1+b
    score=sp.expand(sum(w*s for w,s,_ in atoms)/(1+b))
    value=sp.expand(sum(w*f for w,_,f in atoms)/(1+b))
    if proposal:
        check_between(score,'2.07264365797471161677','2.07264365797471161678')
        check_between(value,'.50001118549703110378','.50001118549703110379')
    else:
        check_between(score,'2.07261682935828667562384430464955130994965','2.07261682935828667562384430464955130994967')
        check_between(value,'.49995643366033934395','.49995643366033934396')
    print(name,'density matrices, score, trial overlap PASS',sp.N(score,45),sp.N(value,30))
run(False)
run(True)
