from normals import *
from pathlib import Path
L=json.load(open('choles.json'))
def margin(a):
 x=[sum(a[i::3])for i in range(3)]+[sum(a[i:i+3])for i in range(0,21,3)]
 return tuple([z-x[0]for z in x[1:3]]+[z-x[3]for z in x[4:]])
def dataset(j):
 s,n,h,a,b,c,d,ex=L[j];U=sorted({tuple(row.tolist())for row in mat(s)[1].T if any(row)})
 return U,ex
