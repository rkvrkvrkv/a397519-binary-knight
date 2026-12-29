"""Exact checks for Bell-Trials and optional evaluation of a planned test.

Run without arguments for the paper's certificates. For counts use
    python3 check_trials.py --plan A0 --counts T C_plus C_minus C_penalty
with a plan chosen before the experiment, the prescribed setting probabilities
and all T trials retained. See Bell-Trials for assumptions and event categories.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt, factorial
from decimal import Decimal, localcontext, ROUND_FLOOR

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
plans = {
    # alternative, white noise, lambda, T
    'A0': ('A', Q(0), Q(49,500), 42000),
    'A1': ('A', Q(1,1000), Q(3,50), 75000),
    'B0': ('B', Q(0), Q(1,20), 70000),
    'B2': ('B', Q(2,1000), Q(7,200), 125000),
    'B5': ('B', Q(5,1000), Q(1,50), 390000),
    'B8': ('B', Q(8,1000), Q(7,1000), 3500000),
}

def probabilities(model):
    # s^2, u^2, su in the construction, or white noise.
    if model=='A':
        S=U=C=Q(1,22)
    elif model=='B':
        S,U,C=Q(9,100), Q(1,16), Q(3,40)
    else:
        assert model=='white'
        return [Q(1,3)]*3,[Q(1,3)]*3,[[Q(1,9)]*3 for i in range(3)]
    assert C*C==S*U
    a=[S/(S+2),Q(1,3),Q(1,3)]
    K=(S+2)*(1+2*U)
    b=[(S+2*U)/K]*3
    # Unit simplex directions have inner product -1/2 or 1.
    J=[[S/K]*3]
    for i in [1,2]:
        J.append([(S+2*t*C+t*t*U)/(3*K) for t in (2 if i==j else -1 for j in range(3))])
    return a,b,J

def rates(model):
    a,b,J=probabilities(model)
    r=[Q(0)]*3
    norm=Q(0)
    for i in range(3):
        for j in range(3):
            mass=Q(1,6) if i==0 else Q(1,10) if j<=i else Q(0)
            for x in (0,1):
                for y in (0,1):
                    prob=J[i][j]
                    if not x: prob=b[j]-prob
                    if not y: prob=(a[i] if x else 1-a[i])-prob
                    assert 0<=prob<=1
                    norm+=mass*prob
                    if i==0 and x:
                        r[1-y]+=mass*prob
                    if i>0 and y and ((j==i and not x) or (j<i and x)):
                        r[2]+=mass*prob
    assert norm==1
    val=-Q(7,3)*a[0]+sum(J[0])-sum(b[i]-J[i][i] for i in [1,2])-sum(J[i][j] for i in [1,2] for j in range(i))
    assert val==Q(4,3)*r[0]-Q(14,3)*r[1]-10*r[2]
    assert val=={'A':Q(1,108),'B':Q(67,5643),'white':-Q(11,9)}[model]
    return r

def factors(lam):
    return [1+lam*w for w in [Q(4,3),-Q(14,3),-10]]

def reciprocal_sqrt_upper(t):
    m=10**14
    u=Q(1+isqrt((m*m*t.denominator)//t.numerator),m)
    assert u*u*t>1
    return u

def test():
    R={name:rates(name) for name in ['A','B','white']}
    assert R['A']==[Q(11,1080),Q(1,1080),0]
    assert R['B']==[Q(4,209),Q(1,418),Q(14,56430)]
    assert R['white']==[Q(1,18),Q(1,9),Q(7,90)]
    for model,r in R.items():
        print(model,*(str(x) for x in r))
    # exp(11.52) > 10^5 using positive terms only.
    bound=Q(288,25)
    assert sum(bound**j/factorial(j) for j in range(41))>10**5
    for name,(model,noise,lam,n) in plans.items():
        r=[(1-noise)*x+noise*y for x,y in zip(R[model],R['white'])]
        drift=sum(p*(1-reciprocal_sqrt_upper(t)) for p,t in zip(r,factors(lam)))
        assert n*drift>bound
        d=n*drift*1000
        print(name,n,'certified T times drift >=',str(Q(d.numerator//d.denominator,1000)))
    for n in range(3,101):
        m=(n-1)*(n+2)//2
        p=Q(1,3*n*(n-1)**2)
        q=(1-p)/(1+n*(n-2)*p)
        score=p*(n*q-(n-Q(2,3)))
        b=n*p*q
        assert p/3<=score<=2*p/3
        assert 2*score/m<=b<=Q(1,n)
        lam=Q(1,8*m)
        assert lam*p*(Q(8,9)+Q(2*n,3))<=score/4
        second=p/2*(q*Q(16,9)+(1-q)*(2*n-Q(4,3))**2)
        assert second<=p*(Q(8,9)+Q(2*n,3))
    print("All rational checks passed.")

def evaluate(plan, counts):
    total,u,v,w=counts
    if min(counts)<0 or total<u+v+w:
        raise ValueError('Check counts and the total number of retained trials')
    with localcontext() as ctx:
        ctx.prec=60
        ctx.rounding=ROUND_FLOOR
        ctx.Emax=999999999
        ctx.Emin=-999999999
        def lower_power(t,n):
            v=Decimal(t.numerator)/Decimal(t.denominator)
            a=Decimal(1)
            while n:
                if n%2: a*=v
                v*=v
                n//=2
            return a
        e=Decimal(1)
        for t,k in zip(factors(plans[plan][2]),[u,v,w]):
            e*=lower_power(t,k)
        print("Conservative lower bound for evidence product",e)
        print("Threshold reached at these counts" if e>=10**6 else "Threshold not certified at these counts")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan',choices=plans)
    parser.add_argument('--counts',nargs=4,type=int)
    args=parser.parse_args()
    if args.plan is None and args.counts is None: test()
    elif args.plan is not None and args.counts is not None: evaluate(args.plan,args.counts)
    else: parser.error('Supply both --plan and --counts or neither')

