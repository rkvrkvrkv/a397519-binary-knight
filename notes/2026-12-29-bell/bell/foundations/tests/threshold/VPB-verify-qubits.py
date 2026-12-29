"""Exact integer/rational checks for the all-N two-qubit reduction. Standard Python 3."""
from fractions import Fraction as Q
from math import comb

def evaluate(c,z):
    # Polynomial F after the three-positive-term reduction.
    d=Q(3,2)-c*z
    H=1+Q(2,3)*(1-c*c)+Q(3,8)*(1-z*z)
    return c*c*d*d+2*(2-c*c)*d*H-c*(1+z)*H/2-Q(5,3)*H*d*d

def to_bernstein(values):
    # Recover univariate coefficients from exact samples by elimination.
    n=len(values)-1
    rows=[]
    for i,y in enumerate(values):
        x=Q(i,n)
        rows.append([comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1)]+[y])
    for j in range(n+1):
        d=rows[j][j]
        assert d
        rows[j]=[entry/d for entry in rows[j]]
        for k in range(n+1):
            if k!=j:
                factor=rows[k][j]
                rows[k]=[entry-factor*pivot for entry,pivot in zip(rows[k],rows[j])]
    return [row[n+1] for row in rows]

def check_rectangle(a,b,p,q,claimed):
    # Input polynomial has bidegree <=(5,4) by inspection.
    values=[[evaluate(a+(b-a)*Q(i,5),p+(q-p)*Q(j,4)) for i in range(6)]
            for j in range(5)]
    rows=[to_bernstein(row) for row in values]
    B=[to_bernstein(col) for col in zip(*rows)]
    minimum=min(map(min,B))
    assert minimum==claimed
    print("rectangle",*(str(x) for x in (a,b,p,q)), "minimum",minimum)
    for row in B:print('  ',*(str(x) for x in row))
    return minimum

def verify():
    minima=[
        check_rectangle(0,Q(3,4),-1,1,Q(39,128)),
        check_rectangle(Q(3,4),1,-1,Q(-1,2),Q(109,1920)),
        check_rectangle(Q(3,4),1,Q(-1,2),Q(2,3),Q(5681,23040))]
    lower=min(minima)/((1+Q(2,3)+Q(3,8))*Q(5,2)**2)
    assert lower==Q(109,24500)>Q(1,240)
    print("three-test excess over 5/3:",lower)
    # Four projections. Check all arithmetic supporting the scalar estimates.
    bound=Q(319,240)
    radius2=3+Q(19,16)-3*bound
    assert radius2==Q(1,5)
    assert 4*(Q(3,5)-Q(3,8))**2>radius2
    assert 2*(Q(7,10)-Q(1,4))**2>radius2
    assert 2*Q(3,5)**2+4*Q(3,5)>3
    assert Q(5,2)*bound-Q(31,64)+Q(3,4)**2-Q(3,4)/2>3
    upper=1+Q(1,9)+Q(3,4)**2/Q(16,3)+Q(2,9)**2*(Q(3,8)+Q(9,8)+Q(3,4))
    assert upper==Q(3059,2304)<bound
    print("four-test upper on tail:",upper)
    print("All checks passed.")
if __name__=="__main__":
    verify()
