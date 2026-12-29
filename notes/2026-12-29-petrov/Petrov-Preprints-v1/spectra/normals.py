from find import *
import PyNormaliz as nm
from collections import Counter
import time,os
nm.NmzSetNumberOfNormalizThreads(1)
def analyze(s):
 words,A=mat(s)
 U=sorted({tuple(row.tolist())for row in A.T if any(row)})
 C=nm.Cone(cone=U)
 H=C.HilbertBasis()
 return len(U),C.Rank(),len(H),C.InternalIndex(),[v for v in H if tuple(v) not in U]
