import numpy as np
from scipy.optimize import linprog
t=2*np.sqrt(2); k=.66153;u=t*k;Q=t/2; R=1/Q;k0=1/(2*(t-2))+1/8/Q;L=np.pi/4
def arrays(x,y,l):
 c=np.cos(x);s=np.sin(x);d=np.cos(y);v=np.sin(y)
 g=lambda x: 2*x/(1+x*x)
 a,b=[g(np.tan((L-z)/2)/(Q-1)) for z in [x,y]]
 a,b=[1-(1-z)**2 for z in [a,b]]
 A,B=np.where(l>0,d,v),np.where(l>0,v,d)
 G,H=np.where(l>0,c,s),np.where(l>0,s,c)
 w=np.array([0*c,t*c*A,t*s*B])
 K=np.array([(1+l*a*b)/4-1+k0*t,(1+a)*(1-l*(-b))/8,(1-a)*(1-l*b)/8])-k0*w
 def change(x,c,s,A,B,first):
  s=np.where(x==0,1,s)
  mp=np.maximum(0,(u-1-u*A)/k)
  mn=(u-1+u*A)/k
  a=np.array([0*c,-t*c*A,t*c*c*B/s])
  r=np.array([-(mp+mn)/2,t*c*A*(1-c)+(mn-mp)/2,t*s*B*(1-c)])/np.where(x==0,1,1-c)
  if not first:
   def sw(z):return np.array([z[0],np.where(l>0,z[1],z[2]),np.where(l>0,z[2],z[1])])
   a,r=sw(a),sw(r)
  return [a,r]
 return [w,-K]+change(x,c,s,A,B,True)+change(y,d,v,G,H,False)
def solve(n):
 grid=np.linspace(0,L,n)
 i,j=np.triu_indices(n); i=i[1:];j=j[1:]; l=np.repeat([1,-1],len(i));i,j=np.tile(i,2),np.tile(j,2)
 mats=arrays(grid[i],grid[j],l)
 cons=[];rhs=[]
 V=np.zeros(2*n+2)
 for it in range(18):
  w,K,A,B,C,D=mats
  E=w+V[0]*K+A*V[2*i+2]+B*V[2*i+3]+C*V[2*j+2]+D*V[2*j+3]
  norm=np.hypot(*E[1:]);m=(E[0]+norm-2-V[1]>1e-8)
  print(it,m.sum(),round(V[0],6),round(V[1],6),round((1+(k0-k)*V[0])/(t-2-V[1]),7),np.max(E[0]+norm-2-V[1]))
  if not np.any(m): break
  U=E[:,m]/np.maximum(norm[m],1e-20);U[0]=1
  data=[(U*z[:,m]).sum(axis=0) for z in mats]
  M=np.zeros((len(U[0]),2*n+2)); row=np.arange(len(U[0]));M[:,0]=data[1];M[:,1]=-1
  for ix,d in zip([2*i+2,2*i+3,2*j+2,2*j+3],data[2:]):M[row,ix[m]]+=d
  cons.append(M);rhs.append(2-data[0])
  sol=linprog([(k0-k)/(2*k),1]+[0]*2*n,np.concatenate(cons),np.concatenate(rhs),bounds=[(0,None),(0,None),(0,0),(0,0)]+[(-1,1),(0,1)]*(n-1))
  if not sol.success:print(sol.message);break
  V=sol.x
  if it==17:
   print([(round(grid[ii],2),round(grid[jj],2),ll,round(y,5)) for ii,jj,ll,y in zip(i,j,l,sol.ineqlin.marginals[:len(l)]) if abs(y)>.0005][:15])
 print(np.stack([grid,V[2::2],V[3::2]],axis=1).round(5))
 return V
if __name__=='__main__':solve(29)
