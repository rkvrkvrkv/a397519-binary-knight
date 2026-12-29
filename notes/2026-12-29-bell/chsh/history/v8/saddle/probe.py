"""Exploratory skew coordinates only. Neither law nor state is known optimal.
Usage: python probe.py /path/to/unpacked-v6 where v6 and quat are siblings.
The output omits overlap, arm normalization and common-frame factors.
"""
import numpy as np,json,sys
from pathlib import Path
root=Path(sys.argv[1]) if len(sys.argv)>1 else (Path(__file__).resolve().parents[2]/'v6').resolve().parent
d=json.loads((root/'quat/audit/proof.json').read_text())
def mat(q):
 w,x,y,z=q
 v=q[1:]
 return (w*w-v@v)*np.eye(3)+2*np.outer(v,v)+2*w*np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
def cols(h):
 p=np.array(d['P'])*1e-6
 x=h/(np.sqrt(2)-1)
 i=min(np.searchsorted(p,x,side='right')-1,len(p)-2)
 r=(p[i+1]-x)/(p[i+1]-p[i])
 a=np.array(d['rows'][i],float)/d['B']
 v=(a @ r**np.arange(a.shape[1]))[:32].reshape(4,2,4)
 M=np.array([[mat(q[0]),mat(q[1])[[1,0,2]][:,[1,0,2]]]for q in v]);return M
def torque(A):return (A-A.transpose(0,2,1))[:,[2,0,1],[1,2,0]]
p,b,m1,m2,r1,r2,z1,z2,v1,v2,n,n2=np.array(json.loads((root/'v6/bracket/witness.json').read_text())['params'])/1e12
q=1-p-m1*(1+n+r1)-m2*(1+r2)
B=q*cols(0)@np.array([np.diag([1,0,0]),np.diag([0,1,0])])
for h,w in [(v1,m1*r1),(v2,m2*r2)]:
 print(h,torque(cols(h).mean(1)))
 B+=w*cols(h)
print('torque',torque(B.mean(1)))
print('weights',d['W'])
