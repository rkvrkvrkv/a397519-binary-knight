"""Right-hand curve and derivative at the two-qutrit threshold."""
from b3 import I,J,Q,seg,rad,ca,co,C,R,Y,L,P
assert __debug__
crr=C(J(R,1),Y).h;cy=C(R,J(Y,1)).d
curv=16*cy/(crr*L*L*L)
print('slope',1/L,'curvature',-curv,flush=True)
assert (1/L).between('.9895099414204','.9895099414206') and curv.between('45.89124963','45.89124965')
def recur(f,x,z,j=0):
 try:
    f(seg(x,z))
    return (1,j)
 except AssertionError:
    if j>24:raise
    m=(x+z)/2
    a,b=recur(f,x,m,j+1),recur(f,m,z,j+1)
    return (a[0]+b[0],max(a[1],b[1]))
def far(r):
 d=R-r
 y=Y-d*d/(10+60*d)
 assert y.between(2,2.021)
 assert C(r,y).pos()
print('far interval',recur(far,Q(0),Q(732,1000)),flush=True)
assert ((R-I('.732'))/(10+60*(R-I('.732')))-I('.002')).pos()
def near(r):
 # enclosure common to all roots in a cell
 ybox=seg('2.02050','2.02080')
 assert C(r,J(ybox,1)).d.pos()
 m=I((r.a+r.b)//2,(r.a+r.b)//2)
 def cfix(y):
    f=C(J(r,1),y)
    return C(m,y)+(r-m)*f.d
 yl=I('2.02050');yh=I('2.02080')
 assert (-cfix(yl)).pos() and cfix(yh).pos()
 # One interval Newton contraction by mean value
 y0=I('2.0207')
 y=y0-cfix(y0)/C(r,J(ybox,1)).d
 assert y.between('2.02050','2.02080')
 cy=C(r,J(y,1)).d
 yp=-C(J(r,1),y).d/cy
 ym=C(J(r,1),J(y,yp)).h/cy
 assert ym.between('.20','.5')
 A=ca(r,y);B=co(r,y);W=2*(2-r*r).sqrt();L=2*(y-2*r);T=2*A/W
 assert (r+r*r-1).pos() and ((2*A*A-1)*B-2*A*rad(A)*rad(B)).pos()
 assert A.between('.89','.95') and B.between('.88','.95') and T.between('.72','.82')
 cp=(2-L*A/4)/(y-L/4);sp=L*rad(A)/(4*y-L)
 cz=(W*T-L/2)/y;sz=W*rad(T)/y
 cr=cp*A-sp*rad(A);sr=cp*rad(A)+sp*A
 cm=cr*((1+B)/2).sqrt()-sr*((1-B)/2).sqrt()
 sm=sr*((1+B)/2).sqrt()+cr*((1-B)/2).sqrt()
 U=2*sz/sr;V=2*sz/rad(B)
 a=U*(1-cr)+V*(1-B)/2
 q=cz-a;H=sz/sm;h=U*V/(U+2*V);M=a+H*cm;b=H*(2-2*cm)-a
 assert cm.pos() and cr.pos() and sp.pos() and cz.pos() and b.pos() and q.pos()
 assert (M-1-q-I('.26')).pos() and (H-h).between(0,'.06') and (H/h).between(1,'1.07')
 assert (q/(2*(1+2*U+V))-I('.006')).pos()
 for t in (H,h):
    assert (U/2-t).pos() and (U-2*t+V-2*(U*U/4+t*t).sqrt()).pos()
    assert (-2*V+U*U*t*t/(2*(U/2-t)*(U/2-t)*(U/2-t))).pos()
 j=((1+B)/2).sqrt()
 p=(U*U/4+H*H-U*H*j).sqrt()
 assert (-2*V+U*U*H*H/(2*p*p*p)).pos()
assert (I('.26')/2*(1-2*I('.0651').sqrt())-I('.06')).pos()
for l in [732,740,750]:
 print('near',l,recur(near,Q(l,1000),Q(min(l+10,740 if l==732 else 758),1000)),flush=True)
print('PASS. Local analytic onset for 0 <= gain <= .0005.')
