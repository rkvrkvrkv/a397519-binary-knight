"""Exact, independent contraction of the four Pauli moment pairs in Q(sqrt(2)).
Computes each measurement pair directly for all 61 occupied components.
Adapted from A4 components.py, for the new rational parameters.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import sys,json
if not __debug__:raise RuntimeError('Assertions required')
src=Path(__file__).resolve().parent/'witness.json'
old=False
p,b,m1,m2,r1,r2,z1,z2,v1,v2,n,n2=[F(x,10**12) for x in json.loads(src.read_text())['params']]
if old:v1,v2=F('.110146763954'),F('.227521334835')
q=1-p-m1*(1+n+r1)-m2*(1+r2)
assert min(p,b,m1,m2,r1,r2,n,q)>0 and not n2
class Ring:
    def __init__(self,a=0,b=0):
        if type(a)==Ring:self.a,self.b=a.a,a.b
        else:self.a,self.b=F(a),F(b)
    def __add__(a,b):b=Ring(b);return Ring(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return Ring(-a.a,-a.b)
    def __mul__(a,b):
        b=Ring(b)
        return Ring(a.a*b.a+2*a.b*b.b,a.b*b.a+a.a*b.b)
    __rmul__=__mul__
    def __eq__(a,b):b=Ring(b);return a.a==b.a and a.b==b.b
    def __str__(a):return str(a.a)+' + sqrt(2)*'+str(a.b)
R=Ring(0,F(1,2))
def G(i,j):return (-1)**(i*j)
def cs(z):return (1-z*z)/(1+z*z),2*z/(1+z*z)
B=(0,1)
# First two in-plane Pauli coefficients. Y is absent from the observables.
def obs(v,l=0):
    a,c=(R,R) if v==None else cs(v)
    if l:a,c=c,a
    return [(a,c),(a,-c)]
center=obs(None)
def flag(i,e):return [(Ring(e*G(i,k)),) for k in B]
target=[[R*G(i,j) for j in B] for i in B]
frame=[[0,0],[0,0]]
size=0
norm=0
def add(w,A,Bb,T,dual=False):
    global norm,size
    if dual:
        add(w/2,Bb,A,list(zip(*T)))
        w=w/2
    for i,j in product(B,repeat=2):
        frame[i][j]+=w*sum(Ring(A[i][k])*Bb[j][l]*T[k][l] for k in range(len(A[i])) for l in range(len(Bb[j])))
    size+=1
    norm+=w
add(b,center,center,target)
for i,e in product(B,(-1,1)):
    add(q/4,flag(i,e),center,[[e*R*G(i,l) for l in B]],True)
    for j in B:
        add(p/8,flag(i,e),flag(j,e*G(i,j)),[[1]])
        for m,z,v in ((m1,z1,v1),(m2,z2,v2)):
            mid=[e*G(i,l)*cs(z)[l!=j] for l in B]
            assert sum(t*t for t in mid)==1
            add(m/8,flag(i,e),obs(v,j),[mid],True)
for j in B:
    for m,r,v in ((m1,r1,v1),(m2,r2,v2)):
        add(m*r/2,center,obs(v,j),target,True)
    for k in B:
        T=[[0,0],[0,0]];T[j][k]=G(j,k);T[1-j][1-k]=-G(1-j,1-k)
        assert T[0][0]*T[1][1]-T[0][1]*T[1][0]==1
        add(m1*n/4,obs(v1,j),obs(v1,k),T)
assert size==61 and norm==1+b
total=sum(G(i,j)*frame[i][j] for i,j in product(B,repeat=2))*(1/norm)
assert all(frame[i][j]*4==total*(G(i,j)*norm) for i,j in product(B,repeat=2))
assert total.b>0
lo=F('2.072612026783876447070')
hi=F('2.072612026783876447071')
if old:
    from decimal import Decimal as D,getcontext
    getcontext().prec=40
    print('fixed', D(total.a.numerator)/D(total.a.denominator)+D(2).sqrt()*D(total.b.numerator)/D(total.b.denominator))
    lo,hi=F('2.0726077532556213181585'),F('2.0726077532556213181586')
assert 0<lo-total.a<hi-total.a and (lo-total.a)**2<2*total.b**2<(hi-total.a)**2
print("Verified component count, mass and exact four CHSH correlators.",size)
print("Total score",total)
print("Enclosed between", lo,hi)

