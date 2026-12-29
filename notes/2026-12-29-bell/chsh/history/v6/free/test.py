import numpy as np
from scipy.optimize import minimize
p,b,m,r,n,tw,ta=.559865,.08945,.137543,.164452,.122261,.0761044,.0957962
q=1-p-m*(1+r+n);R=1/np.sqrt(2);g=m*n
cw,sw=np.cos(2*np.arctan(tw)),np.sin(2*np.arctan(tw))
def val(v,eps,h,j):
 a,A=v[:2]
 x,y,s,S,t,T=np.cos(v[2:])
 G,H,D,E,L,V=np.sin(v[2:])
 d=D*L;B=E*V
 u=(s+t)*A+s*t*A*A if eps==1 else (h*(s-t)*A+s*t*(1-2*A) if h else s*t-.70*A*x*R*(cw*S+sw*T)/r)
 c=b*(2*a*A+2*a*a*A*A-a*a-A*A)+p*(G*H-1)
 c+=q*((1-a*a)*H+(1-A*A)*G+a*y+A*x-2)/2
 c+=m*(d*H+B*G-2)/2
 c+=m*r*(d*(1-A*A)+B*(1-a*a)+u+a*(S+T)+a*a*S*T-2)/2
 c+=g*(d*B-1-eps*s*t*S*T)
 f=p*x*y+g*(s*S-eps*t*T)*(h if eps>0 else 1)+m*(y*j*(cw*s+eps*sw*t)+x*(cw*S+sw*T))/2
 return -c-R*f
for eps in [-1,1]:
 for h,j in [(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]:
    if eps>0 and (j<0 or h==0):continue
    for start in [np.r_[1,1,.6,.6,.5,.5,.98,.98],np.ones(8)*.1,np.r_[1,1,.6,.6,.1,.1,.1,.1]]:
      out=minimize(val,start,args=(eps,h,j),method="SLSQP",bounds=[(0,1)]*2+[(0,np.pi/2)]*6,options={'ftol':1e-14})
      print(eps,h,j,-out.fun,np.round(out.x,3))
