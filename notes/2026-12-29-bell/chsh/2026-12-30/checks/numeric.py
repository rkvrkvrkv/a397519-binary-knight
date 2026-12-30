import mpmath as m
m.mp.dps=50
def budget(r,y):
 a=(2-r*y)/(y-2*r)
 return 2*m.acos(a)+m.acos((4-y-2*r)/(y-2*r))+m.acos(a/m.sqrt(2-r*r))-m.atan2((1+r)*m.sqrt(1-r*r),1-r-r*r)
def deriv(r,y):return m.diff(lambda x:budget(x,y),r)
r,y=m.findroot((budget,deriv),(.7577,2.0207))
print(r,y)
for a in [.732,.72,.7,.69,.65,.6,.5,.4]:
 t=m.findroot(lambda x:budget(m.mpf(a),x),[2.01,2.02])
 print(a,float(t),float((y-t)/(r-a)**2),float((y-t)/(4*(r-a))))
for g in ['.0005','.0008','.001','.002']:
 G=m.mpf(g)
 a,t=m.findroot((budget,lambda a,t:deriv(a,t)+4*G/(1+2*G)*m.diff(lambda x:budget(a,x),t)),(.75,2.0207))
 print(g,a,t,t+2*(t-2*a)*G)
