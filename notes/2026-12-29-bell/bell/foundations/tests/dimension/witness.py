"""Exact probability and Bell loss checks for the two-input witness family.
Run with standard Python 3. Each label pair falls into one of four types.
"""
from fractions import Fraction as Q
import sys

def require(test):
    if not test:
        raise ArithmeticError("witness check failed")

def check(N, example=None):
    if N < 3:
        raise ValueError("the family uses N >= 3")
    r = N-1
    if example is None:
        eta = Q(1,40000*r*N*N)
        price = Q(8*r,3*(r-1))*(1+eta)
        require(eta <= Q(1,40000*r*r))
        require(Q(39675*r*r)*eta < 1)
    else:
        eta, price, target = example
    require(1 < price < 6)
    p = (3,1,0,2)
    # c[k] is the cosine of k times the base angle.
    c = [Q(1),1-eta]
    for k in (2,3):
        c.append(2*c[1]*c[-1]-c[-2])
    loss = Q(0)
    for i,j,w in [(0,2,-1),(0,3,3),(1,2,3),(1,3,3)]:
        y = c[abs(p[i]-p[j])]
        # Conditional probability of each individual pair of this type.
        p00 = y**2/N
        p0a = (1-y**2)/(r*N)
        paa = (1+(y-1)/r)**2/N
        pab = (y-1)**2/(r*r*N)
        require(min(p00,p0a,paa,pab) >= 0)
        require(p00+r*p0a == Q(1,N))
        require(p0a+paa+(r-1)*pab == Q(1,N))
        loss += w*(2*r*p0a+price*r*(r-1)*pab)
    expected = -Q(16,3*N)*eta**3*(12-81*eta+96*eta**2-46*eta**3+8*eta**4)
    require(loss == (target if example else expected) and loss < 0)
    print("N =",N,"price =",price)
    print("exact loss =",loss)
    print("approximate loss = %.8g" % float(loss))

if __name__=="__main__":
    for N in list(map(int,sys.argv[1:])) or [3,4,5,10,100]:
        check(N)
    print("Genuine output examples (separate prices)")
    check(3,(Q(1,34),Q(11,2),Q(-616117,1158603312)))
    check(4,(Q(1,11),Q(9,2),Q(-27570,1771561)))
    check(5,(Q(1,10),Q(4),Q('-0.0121312')))

