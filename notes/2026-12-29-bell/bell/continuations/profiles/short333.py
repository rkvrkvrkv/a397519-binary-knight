"""Four local tests of width bounds, using integers only."""
from itertools import combinations_with_replacement
S=1000
data=[
    (3,0,
    ((2208,-242,132,132),(1864,160,-174,0),(1864,160,0,-174))),
    (4,0,
    ((1354,-291,193,140),(1291,181,-316,120),(866,184,192,-438))),
    (4,2,
    ((1300,-310,200,120),(1300,200,-310,120),(930,190,190,-400))),
    (5,0,
    ((730,-450,270,270),(630,230,-520,270),(630,230,270,-520)))]
AB={3:(190,260),4:(423,-50),5:(539,-110)}
signed={
 3:((1,-1,-1),(-1,1,0),(-1,0,1)),
 4:((1,-1,-1,0),(-1,1,0,-1),(-1,-1,1,1)),
 5:((1,-1,-1),(-1,1,-1),(-1,-1,1))}
def check():
    positive=[]
    for charge,h,tests in data:
        axes=(0,1,2,2) if charge==4 else (0,1,2)
        A,B=AB[charge]
        target=[(A+B*(j==h))*(S**3//2000) for j in range(3)]
        residual=[]
        for f,j in enumerate(axes):
            lhs=sum(signed[charge][r][f]*m*(S-q[j])**2 for r,(m,*q) in enumerate(tests))
            residual.append(lhs-S**3+target[j])
        for j in range(3):
            cost=sum(m*q[j]**2 for m,*q in tests)
            residual.append(target[j]-cost)
        if min(residual)<=0:raise RuntimeError((charge,h,residual))
        positive+=residual
        print(charge,h+1,residual)
    print('smallest slack',min(positive))
    for k in (5,6):
        tot=0;upper=0
        for charges in combinations_with_replacement((3,4,5),k):
            if sum(charges)>20 or 5 not in charges:continue
            tot+=1
            a=sum(AB[t][0] for t in charges)
            b=sum(AB[t][1] for t in charges)
            if b<0 or 5*a+2*b>=10000:raise RuntimeError((charges,a,b))
            upper=max(upper,5*a+2*b)
        print('rows',k,'cases',tot,'maximum',upper,'/ 10000')
    print('PASS')
if __name__=='__main__':check()

