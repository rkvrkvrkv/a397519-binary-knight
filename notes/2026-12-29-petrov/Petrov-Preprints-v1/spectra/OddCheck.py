from Certificate import load,dot,match
def verify():
 P=load('products');L=load('choles');F=load('four')
 for j in ('10','37'):
  s,*_,H=L[int(j)]
  U=sorted({tuple(row)for row in match(s)if any(row)})
  bad={i for i,(k,t)in enumerate(P[j])if k>2}
  R=load('oddproof')[j]
  assert {i for i,y,z,p in R}==bad
  for i,y,z,p in R:
   G=dict(next(a for w,a,t in F[j]if w==i))
   h=H[i]
   assert dot(y,h)==0 and dot(z,h)%2
   for t,g in enumerate(U):
    assert (dot(y,g)>0 if t in G else dot(y,g)==0 and dot(z,g)%4==0)
   assert set(dict(p))==bad
   for l,ids in p:
    assert all(0<=idx<len(U)for idx in ids)
    assert [sum(U[idx][a]for idx in ids)for a in range(21)]==[2*(x+w)for x,w in zip(h,H[l])]
 print('all exceptional pairs and 11 modular witnesses verified')
if __name__=='__main__':verify()
