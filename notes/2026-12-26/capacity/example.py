"""Build the example from the paper and check the cyclic seam, including wraparound."""
from math import gcd,prod
from itertools import product
KNIGHT={(v,h) for v in range(-2,3) for h in range(-2,3) if abs(h*v)==2}

def legal(rows,F,cyclic):
    for i,u in enumerate(rows):
        for v,h in F:
            j=i+v
            if not cyclic and not 0<=j<len(rows):
                continue
            if any(x+h in rows[j%len(rows)] for x in u):
                return False
    return True

def construct(F,M,moduli):
    # A strip with label s has just one mark, in column s, in each row.
    # This example family needs all forbidden offsets to have nonzero horizontal part.
    assert all(h!=0 for v,h in F)
    a=max(abs(v) for v,h in F)
    b=max(abs(h) for v,h in F)
    R=M+a
    assert len(moduli)==R
    assert all(gcd(d,f)==1 for i,d in enumerate(moduli) for f in moduli[:i])
    w=max(moduli)
    W=R*(w+b)
    T=min(prod(moduli[j] for j in range(R) if (r-j)%R<M) for r in range(R))
    rows=[]
    for t in range(R*T):
        A={W+(t%R)*(b+1)}
        for j,d in enumerate(moduli):
            block,pos=divmod(t-j,R)
            if pos<M:
                A.add(j*(w+b)+(block%d))
        assert len(A)==M+1
        rows.append(frozenset(A))
    rows.extend(frozenset({W+(R+i)*(b+1)}) for i in range(a))
    K=1+W+(R+a)*(b+1)
    assert all(0<=x<K-1 for row in rows for x in row)
    assert len(set(rows))==len(rows)
    assert legal(rows,F,True)
    return rows,K,T

def example():
    return construct(KNIGHT,2,[2,3,5,7])

if __name__=="__main__":
    rows,K,T=example()
    assert (K,T,len(rows))==(55,6,26)
    print("Example: width",K,"period",len(rows),"cycles per active group schedule",T)
    print("Zero positions counted from the right, starting at zero")
    for i,row in enumerate(rows):print(i,*sorted(row))
    c=0
    for a,b,M in product(range(4),range(1,4),range(1,4)):
        F={(z,h) for z in range(-a,a+1) for h in range(-b,b+1) if h}
        construct(F,M,[2,3,5,7,11,13][:M+a])
        c+=1
    print(c,"additional cyclic constructions verified")
