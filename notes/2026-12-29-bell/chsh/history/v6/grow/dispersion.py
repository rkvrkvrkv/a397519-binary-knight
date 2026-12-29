"""Two-variable exact Bernstein proof for the unrestricted threshold measure.
Run with Python, SymPy and NumPy, without -O. No data from the search."""
import numpy as np
from math import comb
from fractions import Fraction as F
import sympy as sp
from functools import lru_cache
if not __debug__:raise ValueError("assertions required")
a,b=sp.symbols('a b')
Q=sp.Rational
r=Q(85,1000);P=Q(35903,100000);C=Q(66055,100000);gamma=Q(1828,10000)
L=Q(67558014,10**8);M=Q(20878573,10**8)
w=Q(151,1000);cw=(1-w*w)/(1+w*w);sw=2*w/(1+w*w)
assert 2*L**2>cw*cw and 2*M**2>sw*sw and Q(1414214,10**6)**2>2
def polynomials(p):
    # common factor (1+b^2)^2 for the five basic variables
    d=1+b*b; x=2*b;g=1-b*b
    H=(g+r*(1-a*a)*d)*d
    A=(L*x+p*d)*d; B=(M*x+p*d)*d
    p=p*d*d
    Z=(1+r)*d*d+(P*(a*d)**2+C*x*x-a*x*d)/gamma
    D=A*A+H*H-p*p;J=A*Z+p*B
    return [sp.Poly(v,a,b) for v in [Z-A-B-p,J-D,(Z*Z-B*B-H*H)*D-J**2]]
@lru_cache(None)
def power(m):
    return np.array([[comb(m-i,j-i) if i<=j else 0 for i in range(m+1)] for j in range(m+1)],dtype=object)
@lru_cache(None)
def halves(m):
    lo=power(m)*np.array([2**(m-k) for k in range(m+1)],dtype=object)[:,None]
    return lo,lo[::-1,::-1]
def frame(T,A,B):
    V=sp.Poly(T.as_expr().subs({a:A,b:B},simultaneous=True),a,b)
    M=V.clear_denoms(convert=True)[1]
    n,m=M.degree_list()
    Z=np.zeros((n+1,m+1),dtype=object)
    for (i,j),w in M.terms():Z[i,j]=int(w)
    return power(n)@Z@power(m).T
def tree(V,depth=0,i=0,j=0):
    if (V[0]>=0).all() and any((v>=0).all() for v in V[1:]):return (1,depth)
    assert depth<48,(i,j,depth)
    if depth%2:sons=[tree([v@halves(v.shape[1]-1)[k].T for v in V],depth+1,i,2*j+k) for k in (0,1)]
    else:sons=[tree([halves(v.shape[0]-1)[k]@v for v in V],depth+1,2*i+k,j) for k in (0,1)]
    return sum(s[0] for s in sons),max(s[1] for s in sons)
def prove():
    h=Q(7,10)
    small=polynomials(r*Q(1414214,10**6)*a)
    large=polynomials(r)
    for T,A,B in [(small,h*a,h*a*b),(small,h*a*b,h*b),(small,h*a,h+(1-h)*b),(large,h+(1-h)*a,b)]:
        print(A,B,tree([frame(t,A,B) for t in T]),flush=True)
if __name__=='__main__':prove()
def scalars():
    T=Q('2.07266133463')
    q=Q('1.414213562373095')
    assert q*q<2<(q+Q(1,10**15))**2
    assert 2*(q+Q(1,10**15))-Q(25000000,33079031)<T
    A=Q('1.51153158');B=Q('1.518');X=Q('.99232526');H=Q('-.1335094')
    assert 2*(2*q-T)>A and 4*(T-2)/(1-1/q)<X
    assert Q('1.10773009943')**2<(cw+r)**2+(sw+r)**2
    assert 4*(2*Q('1.10773009943')-T*(1+r))>H
    d=4*(T-2)
    assert (B-d)**2>B*X and (A-d)**2>A*Q('.986')
    assert X-2*Q('.81')*(A-d)+Q('.81')**2*A<Q('.0063')
    assert Q('.986')-2*Q('.0063')-4*Q('.81')**2*(B-A)>Q('.60')*B
    assert X/A<Q('.656504')
    for s in [Q('.60'),Q('.656504')]:
        mu=P+C*s-gamma*H/A
        print('s, mean upper, variance lower',s,float(mu),float(s-mu**2))
        assert mu<Q('.808831') and s-mu**2>Q('.002297')
    assert Q('.002297')>Q('.0479')**2
    print('PASS universal dispersion')
def deterministic():
    # Bound the envelope uniformly over .32170518 <= t <= .344
    from math import isqrt
    def floorroot(n):
        S=10**22
        return Q(isqrt(int(n*S*S)),S)
    w=Q('.11009543');r=Q('.0688058')
    cw=(1-w*w)/(1+w*w);sw=2*w/(1+w*w)
    root=floorroot((cw+r)**2+(sw+r)**2)
    q=floorroot(Q(2));qh=q+Q(1,10**22)
    lo=Q('.809');hi=Q('.823586558900')
    assert lo**2<1-Q('.344') and hi**2>1-Q('.32170518')
    x=lo+(hi-lo)*a
    A=x*cw/q+r;B=x*sw/q+r
    Kh=(2+(1-1/qh)*x*x)/(q-1)
    assert root<q*(1+r)
    Z=3*(1+r)-Kh*(qh*(1+r)-root)
    D=A*A+1-x*x-r*r
    S=A*Z+r*B
    for v in [Z-A-B-r,D,(Z*Z-B*B-1+x*x)*D-S*S]:
        z=frame(sp.Poly(v,a,b),a,b)
        assert np.min(z)>0
    assert (1-Q('2')*(Q('2.07261202678387644')-2)/((1-1/qh)*(2*qh-Q('2.07261202678387644'))))<Q('.344')
    print("PASS strict deterministic obstruction")
if __name__=='__main__':scalars();deterministic()
def across():
    rho=Q('1.414213562373096')
    assert rho*rho>2
    assert 2*(rho-1)<Q('.829')
    A=Q('1.51153158');B=Q('1.518');X=Q('.99232526');H=Q('-.1335094')
    d=4*Q('.07266133463')
    assert P*A+C*X-gamma*H-A+d<Q('.001685')
    assert (1-P-Q('.413'))**2>Q('.829')/16 and C>1-P>Q('.413')
    assert Q('.001685')<Q('.413')*Q('.0041')
    assert Q('.811')**2*A>X
    assert Q('.002297')*A-(Q('.829')+Q('.811')**2)*Q('.0041')/4>Q('.00128')*B
    assert Q('.0715')**2<4*Q('.00128')
    print("PASS variance between lists, invariant under party exchange")
if __name__=='__main__':across()
