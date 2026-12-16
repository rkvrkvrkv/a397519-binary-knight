"""Reproduce the example and constants in Orbit-Decay.pdf.
Pure Python 3.11+. The decimal values are numerical, not interval certificates.
"""
from decimal import Decimal as D, getcontext
getcontext().prec = 55
one, two = D(1), D(2)
def log(x):
    return x.ln() / two.ln()

def entropy(x):
    return -x*log(x)-(one-x)*log(one-x)

def data(p, rate, r):
    p, rate, r = map(D,(p,rate,r))
    C = one-entropy(p)
    Z2 = 4*p*(one-p)
    J = one - log(one+Z2)
    I = -log((3+Z2)/4)/2
    def divergence(x):
        return x*log(x/p)+(one-x)*log((one-x)/(one-p))
    def F(x):
        return one-entropy(x)+divergence(x)
    a = p
    b = p.sqrt()/(p.sqrt()+(one-p).sqrt())
    assert F(b)<rate<C
    for _ in range(165):
        u=(a+b)/2
        if F(u)>rate:
            a=u
        else:
            b=u
    q=(a+b)/2
    E=divergence(q)
    lam=log((one-p)/p)
    A=log((one-q)/q)
    sigma=2*A-lam
    alpha=one-E/(rate-r)
    kappa=lam/(2*sigma)
    assert abs(F(q)-rate)<D('1e-45')
    assert abs(kappa-(D('0.5')+(lam-A)/sigma))<D('1e-45')
    assert rate-r>E and J>rate+r+E and (r==0 or I>r+E)
    return dict(p=p,R=rate,r=r,C=C,J=J,I_0=I,q=q,E=E,sigma=sigma,kappa=kappa,
                alpha=alpha,beta=alpha+kappa,margin1=rate-r-E,
                margin2=J-rate-r-E,margin3=I-r-E)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for args in [('0.1','0.4','0'),('0.1','0.4','0.1'),('0.1','0.5','0.02')]:
        vals=data(*args)
        for k,v in vals.items():
            print(f"{k:10s} {v:.14f}")
        print()
    r=D("0.02")
    C=vals["C"]
    assert 0<r<min(C,vals["J"]-C,vals["I_0"])
    print("Capacity coefficient, plain rows", C)
    print("Capacity coefficient, budget 0.02", C-r)
