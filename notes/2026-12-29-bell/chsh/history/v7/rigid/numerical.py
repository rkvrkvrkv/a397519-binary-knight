from basic import *
from math import comb
A=[.62493,.60899,.14111,.09579,-.29132,-.01541];B=[.32793,.28462,0,0,0,0]
def evaluate(x,y,l):
 c=np.cos(x);s=np.sin(x);d=np.cos(y);v=np.sin(y)
 g=lambda x: 1-((1-x)**2/(1+x*x))**2
 rx,ry=[2.4142*np.tan(z/2) for z in [x,y]]
 a,b=[g((1-z)/(1+.1716*z)) for z in [rx,ry]]
 A1,B1=np.where(l>0,d,v),np.where(l>0,v,d)
 G,H=np.where(l>0,c,s),np.where(l>0,s,c)
 w=np.array([0*c,c*A1,s*B1])
 K=np.array([(1+l*a*b)/4-1+1.957,(1+a)*(1+l*b)/8,(1-a)*(1-l*b)/8])-1.957*w
 def change(x,c,s,Ap,Bp,first,rx,ry):
  s=np.where(x==0,1,s)
  mp=np.where((ry<.596)&(l<0),.46536-Ap,0)
  mn=.46536+Ap
  a=np.array([0*c,-c*Ap,c*c*Bp/s])
  r=np.array([-(mp+mn)/2,c*Ap*(1-c)+(mn-mp)/2,s*Bp*(1-c)])/np.where(x==0,1,1-c)
  if not first:
   def sw(z):return np.array([z[0],np.where(l>0,z[1],z[2]),np.where(l>0,z[2],z[1])])
   a,r=sw(a),sw(r)
  co=lambda w:np.where(x==0,0,sum(comb(5,i)*rx**i*(1-rx)**(5-i)*wi for i,wi in enumerate(w)))
  return a*co(A)+r*co(B)
 E=w-1.025*K+change(x,c,s,A1,B1,True,rx,ry)+change(y,d,v,G,H,False,ry,rx)
 return E[0]+np.hypot(*E[1:])
if __name__=='__main__':
 grid=np.linspace(0,L,602)
 i,j=np.triu_indices(len(grid));i=i[1:];j=j[1:]
 for l in [1,-1]:
  vals=evaluate(grid[i],grid[j],l)
  m=np.argmax(vals);print(grid[i[m]],grid[j[m]],vals[m])
