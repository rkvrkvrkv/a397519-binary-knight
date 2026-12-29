from direct import *
import random
def make(k,p,r,P,R,b,q,B,Q,x,y,X,Y):
 M=[3*k-p-r,p,r,3*k-P-R,P,R,0,0,0,b,3*k-b-q,q,B,3*k-B-Q,Q,x,y,3*k-x-y,X,Y,3*k-X-Y]
 for j in range(3):M[6+j]=7*k-sum(M[j::3])
 return M
def test():
 X=runpy.run_path('Petrov-Parity.py')
 def check(v):
  M=make(*v)
  assert min(scores(M))>0
  k=v[0];L=v[11]+v[12]
  assert k%2 and 0<=2*L-k<=2*(v[2]+v[4]+v[6]+v[8])
  M=[2*z for z in M]
  P=plan(M);X['amounts'](P,M,0,0)
  return [z//2 for z in M]
 for m in range(1,1001):
  k=28*m+13
  M=check([k,m,m,m,m,3*m+1,m,3*m+1,m,4*m+1,10*m+4,4*m+1,10*m+6])
  assert M[6:9]==[k-10*m-4,k-14*m-8,k+24*m+12]and min(M)==m
 print('sharp positive family through m=1000 verified')
if __name__=='__main__':test()
