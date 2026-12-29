"""Rebuild and compare the old rounded table against the hash of final.table.
The all-angle proof in check.py never depends on it."""
import hashlib
from check import *
from math import isqrt
def rt(v):return np.array([2*v[1],v[0]],dtype=object)
S=1<<54
goal='4e6628d0c6a68407d826ffd317974993827e21b876736dc00ee0690971a33316'
def table():
 digest=hashlib.sha256(); count=0
 for i in range(Psize):
    A,Da,ca,sa,_=one_side(i)
    Z=np.zeros((10,6,3,2,33),dtype=object)
    for t in (0,1,2):
        Z[...,t:t+31]+=A[...,None,:]*Da[:,t,None]
    Z=Z@T.T
    controls=np.stack([Da,ca,sa])@T[:,:3].T
    for j in range(33):
        D=M*M*comb(32,j)
        vals=[]
        def record(v,den=D):
            a,b=v
            assert type(a)==type(b)==int and type(den)==int
            x=a*S; y=b*S
            r=isqrt(2*y*y)
            q=(x+(r if y>=0 else -r-1))//den
            assert ge(x-q*den,y) and not ge(x-(q+1)*den,y)
            assert abs(q)<=6*S
            vals.append(q)
        d,c,s=controls[:,:,j]
        for side in (0,1):
            if side==0:
                t,m=k0.denominator,k0.numerator
                record(8*m*rt(d)-3*t*d,D*t)
                record(8*m*c,D*t)
                record(8*m*s,D*t)
            else:
                record(d); record(c); record(s)
            for slots in [(0,),(1,),(2,3),(4,5)]:
                for n in range(10):
                    den=D*2*B*B
                    F0=Z[(n+5*side)%10,:,:,:,j]
                    for slot in slots:
                        r=den
                        a=F0[slot]
                        if side==0:
                            if slot>=2:
                                a=F0[slot//2*2]+(-1)**slot*F0[slot//2*2+1]
                                r*=4
                            x,y,z=a
                            a=np.stack([rt(x+y),rt(x-y),2*z])*WW[n]
                            r*=2*sum(WW)
                        for v in (a[2:] if slot==0 else a):record(v,r)
        assert len(vals)==326
        count+=len(vals)
        digest.update((' '.join(map(str,vals))+'\n').encode())
 print('entries',count,'sha256',digest.hexdigest())
 assert count==268950 and digest.hexdigest()==goal
 print('old table reproduced')
if __name__=='__main__':table()
