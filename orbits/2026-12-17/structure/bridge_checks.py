"""Companion checks for the solvable-group bound and the high-noise calculation.
All finite group assertions use integer arithmetic. The reported root is numerical.
"""
from certify import neglog,S,groups,validate
from decimal import Decimal as D, getcontext
from math import comb
from fractions import Fraction as F
def bound():
    for d,order in [(2,2),(3,6),(4,24),(5,20),(7,42),(8,1344),(9,432),(11,110)]:
        assert order**5 < 2**(8*(d-1))
    def fhi(d):
        x=F(neglog(1,d)[1],S)
        return x*(x+1)
    assert fhi(12)<F(8,5)*11
    def hlow(d):
        return d-F(neglog(1,comb(d,d//2))[1],S)
    a=min(((hlow(s)-F(8,5))/s,s) for s in range(8,81))
    b=min(((hlow(k)-(F(8,5)+fhi(d))/d)/k,k) for k in range(1,8) for d in [80//k+1])
    assert min(a[0],b[0])>F(1,48)
    print("Primitive affine cases 8, first-block cases 73, jump cases 7")
    print("Saving in first-block cases >",int(a[0]*10**7),"/10000000 at worst index",a[1])
    print("Saving in jump cases >",int(b[0]*10**7),"/10000000 at worst index",b[1])

def shifts(x,g):
    return sum(((x>>i)&1)<<a for i,a in enumerate(g))

def fourier():
    # Coefficient Q_j for x_S y_T equals #(g : g S = T)/d.
    # Square each coefficient, then sum by subset size. Compare to (19).
    count=subsets=0
    for name,g in groups():
        d=len(g)
        found=[0]*(d+1)
        for mask in range(1<<d):
            a={}
            for pi in g:
                shifted=shifts(mask,pi)
                a[shifted]=a.get(shifted,0)+1
            found[mask.bit_count()]+=sum(v*v for v in a.values())
            subsets+=1
        expected=[0]*(d+1)
        for order in validate(g):
            for j in range(0,d+1,order):
                expected[j]+=d*comb(d//order,j//order)
        assert found==expected and found[1]==d*d
        count+=len(found)
    print("Walsh identity, subsets",subsets,"coefficients",count)

def direct_spectrum():
    # An independent evaluation at 1/10. Compare Q_x and divergence at
    # the unshifted seed, and check the second-moment identity directly.
    tests=0
    for name,g in groups():
        d=len(g)
        if d>7:continue
        ww=[9**(d-i) for i in range(d+1)]
        den=d*10**d
        sumsq=0
        for x in range(1<<d):
            xs=[shifts(x,pi) for pi in g]
            nums=[sum(ww[(w^y).bit_count()] for w in xs) for y in range(1<<d)]
            assert sum(nums)==den
            mass={}
            for y,n in enumerate(nums):
                mass[n]=mass.get(n,0)+n-d*ww[(x^y).bit_count()]
            assert all(v==0 for v in mass.values())
            sumsq+=sum(n*n for n in nums)
            tests+=1
        # L_t(x,y) = 2^d * Q_x(y), so the total divided by den^2 is its U-moment.
        assert F(sumsq,den**2)==sum((1+F(4,5)**(2*r))**(d//r) for r in validate(g))/d
    print("Direct conditional output checks",tests)

def root():
    getcontext().prec=60
    a,b=D(1),D(2)
    for i in range(170):
        x=(a+b)/2
        if 2*(1-(-x).exp())>x:a=x
        else:b=x
    c=(a+b)/2
    assert abs(2*(1-(-c).exp())-c)<D('1e-49')
    print("c0 (decimal approximation)",f"{c:.24f}")
    print("kappa (decimal approximation)",f"{(c.exp()-1)/(2*c*c*D(2).ln()):.24f}")
if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O")
    bound();fourier();direct_spectrum();root()
    print("All checks passed")
