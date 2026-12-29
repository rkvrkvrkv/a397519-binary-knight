"""Asymmetric cut proof. Exact integer arithmetic, Python 3 and NumPy."""
import numpy as np
from field import verify as v
if not __debug__:raise RuntimeError('enable assertions')
alpha=[272948,258495,-68690,11494,-23]
radius=[139026,110279,0,0,0]
a=[[95482,44390,78474,107324,208185,238250,242524],
   [800537,638200,494543,468742,426242,626975,564143],
   [99479,65058,114424,268292,468224,670845,999967],
   [817378,742150,613473,637589,849373,989487,999999]]
b=[[0,2022,19407,110522,274665,199253,230954],
   [543223,540457,409008,488282,659568,512026,478310],
   [0,863,10289,178494,351533,662591,999971],
   [542238,586641,491234,548405,517408,671741,999989]]
weights=[668548,331452]
gap=200
def lift(center,data):
    old=v.alpha,v.radius,v.params
    try:
        v.alpha,v.radius,v.params=alpha,radius,data
        return v.lift(center)
    finally:
        v.alpha,v.radius,v.params=old
def parts(center,e,lowx,lowy):
    X,Y=lift(center,a),lift(False,b)
    o,c,s=X[:3];O,d,z=Y[:3]
    H,P,T=v.row(X,Y,e,lowy)
    h,r,t=v.row(Y,X,e,lowx)
    def tr(terms):return [(k,y,x) for k,x,y in terms]
    H+=tr(h);P+=tr(r if e==1 else t);T+=tr(t if e==1 else r)
    H.append((2*(1871100-750000-gap),o,O))
    P.append((-2*1871100,c,d if e==1 else z))
    T.append((-2*1871100,s,z if e==1 else d))
    for w,(p,q,y,u),(g,f,Y1,U) in zip(weights,X[6],Y[6]):
        H.extend([(e*w//2,y,Y1),(w//2,u,U)])
        P.append((w//4,p+q,g+e*f))
        T.append((w//4,p-q,g-e*f))
    return H,P,T
def run():
    assert sum(weights)==10**6 and all(0<w and w%4==0 for w in weights)
    assert min(radius)>=0 and all(0<=x<=10**6 for row in a+b for x in row)
    splits=[(149,250,False),(101,250,True)]
    jobs=[(True,1,None,None),(False,1,None,None)]
    jobs.extend((True,-1,None,y) for y in splits)
    jobs.extend((False,-1,x,y) for x in splits for y in splits)
    leaves=depth=0
    for center,sign,x,y in jobs:
        print(center,sign,x,y,flush=True)
        H,P,T=parts(center,sign,x==splits[0],y==splits[0])
        det=v.tensor(v.prodterms(H,1))+v.tensor(v.prodterms(P,-1))+v.tensor(v.prodterms(T,-1))
        for poly in [v.tensor(H),det]:
            num,d=v.positive(v.cut(v.cut(poly,x,0),y,1))
            leaves+=num;depth=max(depth,d)
            print(num,d,flush=True)
    print("PASS",gap,"millionths;",leaves,"leaves; depth",depth)
if __name__=="__main__":run()

