"""Exact recognition and construction in the region of Theorem 1.
With no arguments use the 357-edge matrix. Optional input is a JSON matrix
given as seven rows of three integers. Optional second argument is a scale.
The returned words use the reordered rows and columns printed first.
"""
from direct import *
from itertools import permutations
import sys
def decide(matrix):
 if len(matrix)!=7 or any(len(row)!=3 or any(type(v)!=int or v<0 for v in row)for row in matrix):
  raise ValueError('Expected seven rows of three nonnegative integers')
 k=sum(matrix[0])//3
 if k==0 or any(sum(row)!=3*k for row in matrix)or any(sum(c)!=7*k for c in zip(*matrix)):
  raise ValueError('Expected row sum 3k and column sum 7k with k positive')
 for cols in permutations(range(3)):
  for rows in permutations(range(7)):
   M=[matrix[i][j]for i in rows for j in cols]
   if min(scores(M))<=0:continue
   k,p,r,P,R,b,q,B,Q,x,y,X,Y=params(M)
   a=2*(X+Y)-k;c=2*(r+R+q+Q)-a
   return dict(M=M,row_order=[i+1 for i in rows],column_order=[j+1 for j in cols],k=k,slack=[a,c],spectrum='empty' if min(a,c)<0 else 'even' if k%2 else 'all')
 return None
def main():
 if len(sys.argv)>1:matrix=json.load(open(sys.argv[1]))
 else:
  M=json.load(open('min0.json'))[1];matrix=[M[i:i+3]for i in range(0,21,3)]
 s=int(sys.argv[2])if len(sys.argv)>2 else 2
 assert s>0
 v=decide(matrix)
 if not v:print('Outside the certified region. No conclusion.');return
 if v['spectrum']!='empty'and (s*v['k'])%2==0:
  M=[s*x for x in v['M']];w=plan(M)
  runpy.run_path('Petrov-Parity.py')['amounts'](w,M,0,0)
  v.update(scale=s,T=sum(t for p,t in w),words=w)
 else:v.update(scale=s,impossible=True)
 print(json.dumps(v))
if __name__=='__main__':main()
