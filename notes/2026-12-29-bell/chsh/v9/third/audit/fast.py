from check_fields import *
import subprocess
def fast(H,Z,X,packed=False):
 U,V,W=map(mat,(H,Z,X))
 n,m=U.shape
 t=f"{n} {m}\n"+''.join(" ".join(str(x) for x in M.ravel())+"\n" for M in (U,V,W))
 r=subprocess.run((["./bern_packed","packed"] if packed else ["./bern"]),input=t,capture_output=True,text=True,check=True)
 return tuple(map(int,r.stdout.split()))

if __name__=="__main__":
 from functools import partial
 for controls,a in [(arm,False),(link,True)]:
  proof(controls,asym=a,fast=partial(fast,packed=True))
