"""Central-band trace test, evaluated in Z[sqrt(2)] by the same Bernstein arithmetic."""
from corners import add,mul,poly,bern,p,a,F,math,np
UA=['.295','.012','-.835']
VA=['2.367','-2.2','1.718']
UB=['.276','-.053','-.223']
VB=['1.988','-1.35','.362']
def local(left,right,U,V):
    x=poly(left,right-left)
    def at(t):
        u,b,c=map(F,t)
        return add(poly(u),b*x,c*mul(x,x))
    if U is None:
        assert V is None
        u=v=poly(0)
    else:
        u=at(U)
        v=add(poly(1),-mul(x,at(V)))
    one=poly(1)
    u2,v2=mul(u,u),mul(v,v)
    a1,b1=add(one,u2),add(one,v2)
    a2,b2=add(one,-u2),add(one,-v2)
    den=mul(a1,b1)
    alpha,beta=mul(a2,b1),mul(a1,b2)
    tau=4*mul(u,v)
    y=mul(a2,b2)
    q=mul(x,x)
    def pair(f,g):
        return a([bern(f,15),bern(g,15)])
    def trig(f):
        return pair(mul(f,add(poly(1),3*q)),mul(f,-2*q))
    ca=pair(mul(den,add(poly(1),-3*q)),mul(den,2*q))
    sa=pair(mul(den,-2*x),mul(den,2*x))
    return (*map(trig,[den,alpha,beta,tau,y]),ca,sa)
def check(A,B,gap):
    k=F('.786')
    d,r,t,g,y,c,s=A
    D,R,T,G,Y,C,S=B
    ot=p.outer
    cnt=0
    for e in (1,-1):
        h=(4*k*F('2.0726')-1-gap)*ot(d,D)+ot(g,G)+e*ot(y,Y)
        z=p.rt(ot(r,R)+e*ot(t,T))*F(1,2)-8*k*(ot(c,C)+e*ot(s,S))
        x=p.rt(ot(t,R)+e*ot(r,T))*F(1,2)-8*k*(ot(s,C)+e*ot(c,S))
        W=a([h,z,x])
        den=math.lcm(*(w.denominator for w in W.flat))
        W=np.vectorize(lambda w:int(w*den),otypes=[object])(W)
        n,dep,exc=p.prove(W)
        assert exc==0
        cnt+=n
    return cnt
def main():
    gap=F('.015'); low=F('.38')
    B=local(F(0),F(1),UB,VB)
    n=check(local(F(0),F('.6'),UA,VA),B,gap)
    # Identity on x >= 3/5.
    n+=check(local(F('.6'),F(1),None,None),B,-low)
    print('PASS middle leaves',n,'minimum mass',gap/(gap+low))
if __name__=='__main__':main()
