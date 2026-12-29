import os,sys,runpy
from pathlib import Path
src=Path('.')
X=runpy.run_path(str(src/'Petrov-Parity.py'))
from itertools import permutations,combinations,product
import numpy as np,json
from scipy.optimize import milp,LinearConstraint,Bounds
W=np.array(X['weights']()).reshape(-1,21)
def state(p):
 return tuple((tuple(i-3 for i in v if i>=3),tuple(i for i in range(3) if i not in v))for v in p)
def mat(s):
 words=[]
 for rr,ll in state(s):
  for r in permutations(rr):
   v=['-']*3
   for i,j in zip(r,ll):v[j]=str(i+1)
   words.append(''.join(v))
 A=np.array([[int(w[j]==str(i+1))for w in words]for i in range(7)for j in range(3)])
 return words,A
