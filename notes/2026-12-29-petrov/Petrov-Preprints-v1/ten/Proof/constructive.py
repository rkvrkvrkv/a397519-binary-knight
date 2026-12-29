"""Positive side of the entire two-parameter theorem, without any search.
Each triple lists the row for A, B and C respectively. A dash omits a letter.
Each multiplicity is an integer linear form in (k,a). Checking its values on
both boundary rays proves all the counts and nonnegativity on the sector.
The cyclic intervals are verified even before deletion of zero-length blocks.
"""
import sys
assert __debug__
def plan(k,a,b):
 if b==0:
  assert 0<6*a<=k<=7*a
  return 7*k+a,[
   ('5-7',a),('75-',a),('157',k-2*a),('153',k+a),('143',k+a),
   ('463',7*a-k),('436',k-6*a),('643',a),('346',k-4*a),('246',k+a),
   ('276',4*a),('267',k-3*a),('257',k-2*a),('-57',a)]
 assert 0<7*a<=k<=10*a
 return 9*k-3*a,[
  ('1-7',k-3*a),('173',10*a-k),('137',k-7*a),('143',2*k),('43-',a),
  ('34-',k-4*a),('24-',3*a),('25-',k-3*a),('256',2*k),('576',a),
  ('657',a),('756',a),('-76',k-7*a),('-67',4*a),('--7',k)]
def check(k,a,b):
 T,L=plan(k,a,b)
 M=[(3*k,0,0)]*2+[(k-4*a,k-6*a,k+10*a)]+[(a,3*k-a,0)]*2+[(a,4*a,3*k-5*a)]*2
 assert all(n>=0 and len(s)==3 and set(s)<=set('-1234567') and
            len(set(s)-{'-'})==3-s.count('-')for s,n in L)
 assert sum(n for s,n in L)==T
 def interval(y):
  assert sum(u and not y[i-1] for i,u in enumerate(y))==1
 for i,v in enumerate(M,1):
  interval([str(i) in s for s,n in L])
  assert tuple(sum(n for s,n in L if s[j]==str(i))for j in range(3))==v
 for j in range(3):
  interval([s[j]!='-'for s,n in L])
  assert sum(n for s,n in L if s[j]!='-')==7*k
 return T,L
if __name__=='__main__':
 for b,(lo,hi) in enumerate(((6,7),(7,10))):
  x=check(lo,1,b);y=check(hi,1,b)
  assert [s for s,n in x[1]]==[s for s,n in y[1]]
  print('PASS: both generating rays',lo,hi,'and every cyclic activity pattern.')
 if len(sys.argv)>1:
  k,a=map(int,sys.argv[1:]);T,L=check(k,a,int(k>7*a))
  print('T =',T)
  for s,n in L:
   if n:print(s,n)
