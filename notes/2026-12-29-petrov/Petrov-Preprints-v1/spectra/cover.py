from margins import *
from glob import glob
import os
perm=np.array([[3*p[i]+q[j]for i in range(7)for j in range(3)]for p in permutations(range(7)) for q in permutations(range(3))],dtype=np.int16)
def Ys(j):
 U,ex=dataset(j)
 C=nm.Cone(cone=U)
 Y=np.array(C.SupportHyperplanes()+C.Equations()+[[-x for x in e]for e in C.Equations()],dtype=np.int32)
 return Y
