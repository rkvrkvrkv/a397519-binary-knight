"""Independent exact tests for Bell-VPB.tex, from eq. (sc:row) to endcor.
All comparisons use rationals. Coefficient checks by univariate interpolation.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
C=F(2,3); A=F(7,4)
def check_expansion(v,k,R,d):
    u=v*v+(1-v)**2-R
    q=1-k*u
    r=q/2-d
    X=r+k*v*v
    overlap=v*X-(1-v-R/(2*(1-v)))/2
    L=k*(1+k*u)*v*v-2*k*v*overlap-2*r*r
    def poly(k):
        return ((1-F(3,2)*k)/2+(k*k-k/2)*(2*v-1)**2/2+
                k*R*(1-k+2*k*v+v/(2*(1-v))))
    assert L==2*(q+k*v*v)*d-2*d*d-poly(k)-k*k*R*R/2
    assert (poly(k)-poly(C))/(C-k)==(F(3,4)-(C+k-F(1,2))*(2*v-1)**2/2-
                                      R*(1+(C+k)*(2*v-1)+v/(2*(1-v))))
    assert poly(C)==(2*v-1)**2/F(18)+C*R*(1-C+2*C*v+v/(2*(1-v)))
def evaluate(t):
    u=t*(1-t)
    Q0=1-C*(1-2*u)
    a=Q0/(2*t);b=Q0/(2*(1-t))
    H0=Q0*Q0/(4*u)-C*(2-Q0)/2
    assert H0==(2*t-1)**2*(1-8*u)/(36*u)
    Z=-H0/(C*(1-t)*(a+b+C/2))
    assert Z==(2*t-1)**2*(8*u-1)/(4*(1-t)*(1+6*u))
    Y=1-t-Z
    assert H0+(2*A-a-b)*(2*t-1)**2/18==(2*t-1)**2*(2-7*u)/(108*u)
    V=2*C*Y*(a+b+C/2)+b*b-A*A
    V+=2*C*Y*(A-a)*(1-C+2*C*t+t/(2*(1-t)))
    V+=2*C*t*(A-b)*(1-C+2*C*Y)
    result=V*432*t*(1-t)**2*(1+6*u)
    assert result==sum(c*t**i for i,c in enumerate([80,-447,-2274,19627,-41734,30898,-1424,-4608]))
    return result
def interpolate(values):
    rows=[[F(k)**i for i in range(len(values))]+[v] for k,v in enumerate(values)]
    for i in range(len(rows)):
        pivot=rows[i][i];assert pivot
        rows[i]=[x/pivot for x in rows[i]]
        for j in range(len(rows)):
            if i==j:continue
            u=rows[j][i]
            rows[j]=[x-u*y for x,y in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]
def main():
    for v,k,R,d in product([F(j,8) for j in range(1,8)],[F(j,7) for j in range(1,6)],
                           [F(j,12) for j in range(4)],[F(j,9) for j in range(4)]):
        check_expansion(v,k,R,d)
    print("Substitution, kappa difference quotient, and specialization agree exactly on a degree-determining grid.")
    for l,r in [(F(1,2),F(3,4)),(F(3,4),F(6,7))]:
        co=interpolate([(1+i)**7*evaluate((l+r*i)/(1+i)) for i in range(8)])
        assert min(co)>0
        print("Interval",l,r,"transformed coefficients in ascending order",*[str(v) for v in co])
    print("All scalar polynomial checks passed.")
if __name__=="__main__":main()
