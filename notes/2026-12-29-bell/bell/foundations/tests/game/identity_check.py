"""Independent exact check of the game table and the pure-qubit strategy curve."""
from itertools import product
from sympy import Matrix, eye, sqrt, Rational, kronecker_product, simplify, symbols
table = (
    ((0,1),(1,1),(1,0)),
    ((0,1),(1,1),(1,1)),
    ((0,1),(1,0),(1,0)),
)
def classical(a,b):
    return sum(table[j][i]==(b[j],a[i]) for i,j in product(range(3),repeat=2))
def verify_table():
    best=0
    for a0,p,q,b0,b1,b2 in product([0,1],repeat=6):
        w=classical((a0,p,q),(b0,b1,b2))
        loss=(1-a0)*(3-b0-b1-b2)
        assert w==3+(p-q)*b0+(p+q-1)*(b1-b2)-loss
        best=max(best,w)
    assert best==4
    print("All 64 deterministic table scores and multilinear expansion verified. Classical value 4/9.")
def verify_curve():
    I=eye(2)
    X=Matrix([[0,1],[1,0]])
    Z=Matrix([[1,0],[0,-1]])
    # Schmidt vector (1,k) / sqrt(1+k^2), 0<=k<=1
    k=symbols('k',positive=True)
    a=1/sqrt(1+4*k**2)
    b=2*k/sqrt(1+4*k**2)
    psi=Matrix([1,0,0,k])/sqrt(1+k**2)
    Alice=[I,(I+b*X+a*Z)/2,(I+b*X-a*Z)/2]
    Bob=[(I+Z)/2,(I+X)/2,(I-X)/2]
    for E in Alice+Bob:
        assert (E*E-E).applyfunc(simplify)==I-I
    m=[]
    for j in range(3):
        for i in range(3):
            y2,y1=table[j][i]
            A=Alice[i] if y1 else I-Alice[i]
            B=Bob[j] if y2 else I-Bob[j]
            m.append(simplify((psi.T*kronecker_product(A,B)*psi)[0]))
    S=simplify(sum(m)-3)
    z=(1-k**2)/(1+k**2)
    assert simplify(S**2-(1+z)**2/4-(1-z**2))==0
    optimum=simplify(S.subs(k,1/sqrt(2)))
    assert simplify(optimum-2/sqrt(3))==0
    print("Projectors, 9 exact probabilities and attained curve verified.")
    print("At optimum the 9 success probabilities are")
    print(Matrix(3,3,[simplify(v.subs(k,1/sqrt(2))) for v in m]))
    print("Exact attained value",simplify((3+optimum)/9))
if __name__=="__main__":
    verify_table()
    verify_curve()
