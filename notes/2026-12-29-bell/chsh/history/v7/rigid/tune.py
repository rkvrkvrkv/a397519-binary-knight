from basic import *
from math import comb
import os
def solve(n,d,lam=2.9):
 grid=np.sort(np.r_[np.linspace(0,L,n-2),.0008,2*np.arctan(.596/2.4142)])
 i,j=np.triu_indices(n); i=i[1:];j=j[1:]; l=np.repeat([1,-1],len(i));i,j=np.tile(i,2),np.tile(j,2)
 mats=arrays(grid[i],grid[j],l)
 cons=[];rhs=[]
 v=np.tan(grid/2)/(Q-1)
 basis= np.array([comb(d,k)*v**k*(1-v)**(d-k) for k in range(d+1)]).T;basis[0,:]=0
 V=np.ones(2*d+3)*.1; V[0]=0
 for it in range(50):
  w,K,A,B,C,D=mats
  a=basis@V[1:d+2];r=basis@V[d+2:]
  E=w+lam*K+A*a[i]+B*r[i]+C*a[j]+D*r[j]
  norm=np.hypot(*E[1:]);m=(E[0]+norm-2.0015-V[0]*(.025+2-v[i]-v[j])>1e-6)
  print(it,m.sum(),round(V[0],6),np.max(E[0]+norm-2.0015-V[0]*(.025+2-v[i]-v[j])))
  if not np.any(m): break
  U=E[:,m]/np.maximum(norm[m],1e-20);U[0]=1
  data=[(U*z[:,m]).sum(axis=0) for z in mats]
  M=np.zeros((len(U[0]),len(V)));M[:,0]=-(.025+2-v[i[m]]-v[j[m]])
  M[:,1:d+2]=data[2][:,None]*basis[i[m]]+data[4][:,None]*basis[j[m]]
  M[:,d+2:]=data[3][:,None]*basis[i[m]]+data[5][:,None]*basis[j[m]]
  cons.append(M);rhs.append(2.0015-data[0]-lam*data[1])
  sol=linprog([1]+[0]*(len(V)-1),np.concatenate(cons),np.concatenate(rhs),bounds=[(-.1,None)]+[(-1,1)]*(d+1)+[(0,1)]*(d+1))
  if not sol.success:print(sol.message);break
  V=sol.x
 print(V.round(6))
 return V
if __name__=='__main__':solve(60,5)
