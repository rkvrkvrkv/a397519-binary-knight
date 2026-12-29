"""Independent high-precision check of the asymptotic strategy by direct event probabilities."""
from mpmath import mp
mp.dps=90
I=mp.eye(2)
X=mp.matrix([[0,1],[1,0]])
Z=mp.matrix([[1,0],[0,-1]])
def proj(v):return v*v.T/(v.T*v)[0]
def trace(M):return M[0,0]+M[1,1]
def evaluate(e, optimize_bob=False):
    eta=1/(mp.mpf(7)/3-e)
    w=2*mp.sqrt(6*e/5)
    alpha=mp.pi/4-5*w/16
    c,s=mp.cos(alpha),mp.sin(alpha)
    a=mp.matrix([mp.sin((alpha+w)/2),mp.cos((alpha+w)/2)])
    b=mp.matrix([-a[1],a[0]])
    A=[proj(a),(I+c*Z+s*X)/2,(I+c*Z-s*X)/2]
    M=[A[1]+A[2],I-A[1]+A[2],I-A[2]]
    vectors=[M[0]**-1*a,M[1]**-1*a,A[2]*a]
    v=[x/(a.T*x)[0] for x in vectors]
    u=[(b.T*x)[0] for x in v]
    R=10/(7*e**2)
    r=3*u[2]/7
    p=1/(1+R+r*r)
    # state coefficient matrix in Alice ambient basis and Bob standard basis
    psi=mp.sqrt(p)*mp.matrix([[a[0]+r*b[0],mp.sqrt(R)*b[0]],
                              [a[1]+r*b[1],mp.sqrt(R)*b[1]]])
    assert abs(trace(psi*psi.T)-1)<mp.mpf('1e-74')
    B=[proj(psi**-1*x) for x in v]
    if optimize_bob:
        for i in range(3):
            values,V=mp.eigsy(psi.T*(A[0]-M[i])*psi)
            B[i]=proj(V[:,1])
    for P in A+B:assert mp.norm(P*P-P)<mp.mpf('1e-72')
    def pr(P,Q):return trace(psi.T*P*psi*Q.T)
    score=-pr(A[0],I)/eta+sum(pr(A[0],P) for P in B)
    score-=sum(pr(I-A[j],B[j]) for j in [1,2])
    score-=sum(pr(A[i],B[j]) for i in range(3) for j in range(i))
    assert score>0
    return score
if __name__=="__main__":
    print('gamma, eta, direct score, direct/gamma^3, optimized Bob/gamma^3')
    for e in [mp.mpf(7)/3-1000/mp.mpf(429)]+[mp.mpf(10)**(-k) for k in (3,4,6,9,15,20)]:
        V=evaluate(e);U=evaluate(e,True)
        print(*(mp.nstr(x,17) for x in (e,1/(mp.mpf(7)/3-e),V,V/e**3,U/e**3)))
    assert abs(V/e**3-mp.mpf(7)/30)<1e-13
    print('Ratios converge to 7/30 as predicted.')
