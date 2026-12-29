"""Public cross-check. Run with Python 3 and NumPy, e.g.
python review_upper.py v9/upper
The argument is a directory containing check.py and final.json.
No files written. This physical-operator comparison samples all patch pairs
at rational nodes. It complements, and does not replace, the Bernstein proof.
"""
from fractions import Fraction as Q
from pathlib import Path
import math, json, sys
if not __debug__:
    raise RuntimeError("Enable assertions")
sys.dont_write_bytecode=True

def sinlo(x):
    return sum((-1)**j*x**(2*j+1)/math.factorial(2*j+1) for j in range(8))
def sinhi(x):
    return sinlo(x)+x**17/math.factorial(17)
def coslo(x):
    return sum((-1)**j*x**(2*j)/math.factorial(2*j) for j in range(8))
def atanlo(x):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
def atanhi(x):
    return atanlo(x)+x**33/33

def constants():
    # Machin's identity and alternating series on [0,1).
    lowpi=16*atanlo(Q(1,5))-4*atanhi(Q(1,239))
    uppi=16*atanhi(Q(1,5))-4*atanlo(Q(1,239))
    assert Q('3.14159265358979')<lowpi<uppi<Q('3.14159265358980')
    rtlo=Q(math.isqrt(2*10**60),10**30)
    rthi=rtlo+Q(1,10**30)
    assert rtlo**2 < 2 < rthi**2
    beta=Q('2.01')
    h=Q('.098368')
    Jhi=2-lowpi/2+2*(sinhi(h)+1-coslo(h)-h)
    assert Jhi>0
    assert Q(1,2)+(beta*sinlo(h)-2*h)/(2*Jhi)>Q('.50075813706')
    h=Q('.0945')
    assert Q(1,2)+(beta*sinlo(h)-2*h)/(4*(rthi-1)*(uppi/4+h))>Q('.50045437')
    print("Both one-bit window roundings PASS")
    lo=Q('2.07261682935828')
    hi=Q('2.07266125466431')
    k=Q(13231611,20000000)
    assert hi-Q(1,10**14)<2*rtlo-1/(2*k)<2*rthi-1/(2*k)<hi
    assert hi-lo==Q('.00004442530603')
    z0=Q('1.871119')
    assert 2*rthi*(1-1/(2*z0))<Q('2.072615462114')
    slope_gap=1/(2*(2*rthi-lo))-z0/(2*rtlo)
    assert 4*slope_gap/Q('.11')>Q('.00004351')
    assert 4*slope_gap/3>Q('.00000159')
    assert 4*slope_gap*(2*rtlo-hi)/Q('.11')>Q('.00003288')
    # Only a width comparison with these two explicitly specified endpoints.
    wlo=(16+14*rtlo)/17-(2+Q('.061')*(2*rthi-2))
    whi=(16+14*rthi)/17-(2+Q('.061')*(2*rtlo-2))
    ratio=wlo/(hi-lo)
    n=math.floor(ratio*10**6)
    assert n < ratio*10**6 < whi/(hi-lo)*10**6 < n+1
    print("Crossover, interval width, Section 4 constants PASS")
    print("Kaniewski/Valcarce baseline width divided by rounded v9 width lies in",n,"to",n+1,"millionths")
    return k

# Pairs (p,q) represent p+q*sqrt(2).
def add(*a):return (sum(t[0] for t in a),sum(t[1] for t in a))
def scale(a,t):return (a[0]*t,a[1]*t)
def mul(a,b):return (a[0]*b[0]+2*a[1]*b[1],a[1]*b[0]+a[0]*b[1])
def om2(a,b):return (2*a[2]*b[2],(a[0]+a[1])*b[0]+(a[0]-a[1])*b[1])

def rows(raw,i,u,D):
    # Evaluate the input response rows first. No polynomial products here.
    g=raw['B']*D**15
    vals=[sum(v*u**k*D**(15-k) for k,v in enumerate(row)) for row in raw['rows'][i]]
    out={}
    for m in range(10):
        for j in range(2):
            if m in (0,1,5,6):
                b=8*(0,1,5,6).index(m)+4*j
                w,x,y,z=vals[b:b+4]
                # Physical column form of q v q*, axes X,Z,Y before exchange.
                matrix=[[w*w+x*x-y*y-z*z, 2*(x*y+w*z), 2*(x*z-w*y)],
                        [2*(x*y-w*z), w*w+y*y-x*x-z*z, 2*(y*z+w*x)],
                        [2*(x*z+w*y), 2*(y*z-w*x), w*w+z*z-x*x-y*y]]
                d=[0,0,0]
            else:
                b=32+4*(2,3,4,7,8,9).index(m)
                x,y,z,t=vals[b:b+4]
                matrix=[[x*g,0,0],[0,y*g,0],[0,0,z*g]]
                d=[0,0,t*g]
            order=([0,1,2],[1,0,2])[j]
            out[m,j]=([[matrix[c][r] for r in order] for c in order],d)
    p=raw['P'][i]*u+raw['P'][i+1]*(D-u)
    x=10**6*D
    angle=((x*x+3*p*p,-2*p*p),(x*x-3*p*p,2*p*p),(-2*p*x,2*p*x))
    return out,angle

def transformed_column(M,i,j,k,bob):
    # Generator A swaps Alice's planar axes and half-turns Bob about X.
    # Generator B does the exchange. Apply A first, then B.
    sign=1
    for bit,swap in ((j,not bob),(k,bob)):
        if not bit:continue
        if swap and i<2:i=1-i
        elif i==2 or not swap and i==1:sign=-sign
    return tuple(sign*v for v in M[i])

def direct(A,B,raw,k):
    As,(d,c,s)=A
    Bs,(e,f,t)=B
    ang=mul(d,e)
    # Simultaneous spin and conjugation leave the following terms only.
    ix=[(0,0),(1,1),(1,0),(0,1),(2,2)]
    terms=[(0,0)]*6
    for m in range(10):
        for j in range(2):
            for l in range(2):
                X,a=As[m,j]
                Y,b=Bs[(m+5)%10,l]
                xa=[transformed_column(X,i,j,l,False) for i in range(3)]
                yb=[transformed_column(Y,i,j,l,True) for i in range(3)]
                now=[om2(xa[r],yb[h]) for r,h in ix]+[om2(a,b)]
                terms=[add(v,scale(w,raw['W'][m%5])) for v,w in zip(terms,now)]
    xx,zz,zx,xz,yy,dc=terms
    kn,kd=k.numerator,k.denominator
    # Denominator of physical average = 8*g^4*sum(W+W).
    # check.py uses four times that scale.
    pref=32*raw['B']**4*(sum(raw['W'])*2)
    for sg in (1,-1):
        H=add(dc,scale(yy,sg))
        Z=add(xx,scale(zz,-sg))
        X=add(zx,scale(xz,sg))
        op=[mul(ang,(-3*kd,8*kn)),
            scale(add(mul(c,f),scale(mul(s,t),sg)),-8*kn),
            scale(add(mul(s,f),scale(mul(c,t),sg)),-8*kn)]
        yield sum((add(scale(mul(v,ang),4*kd),scale(o,pref*D**60))
                   for v,o in zip((H,Z,X),op)),())

def compare(path,k):
    import numpy as np
    sys.path.insert(0,str(path.resolve()))
    import check
    assert Path(check.__file__).resolve()==(path/'check.py').resolve()
    raw=json.loads((path/'final.json').read_text())
    assert k==Q(raw['k'])
    tabs=[check.one_side(i) for i in range(25)]
    us=[1+(i*17)%30 for i in range(25)]
    us[0]=D
    us[-1]=0
    vecs=[np.array([u**j*D**(32-j) for j in range(33)],dtype=object) for u in us]
    mat=[rows(raw,i,u,D) for i,u in enumerate(us)]
    tested=0
    for i in range(25):
        for j in range(i,25):
            for ref,poly in zip(direct(mat[i],mat[j],raw,k),check.coefficients(tabs[i],tabs[j],k)):
                assert tuple(vecs[i]@poly@vecs[j])==ref,(i,j)
                tested+=1
    assert tested==650
    print("Direct physical operator versus polynomial assembly PASS",tested,"exact sampled sector comparisons")

if __name__=="__main__":
    D=31
    k=constants()
    if len(sys.argv)>1:compare(Path(sys.argv[1]),k)
