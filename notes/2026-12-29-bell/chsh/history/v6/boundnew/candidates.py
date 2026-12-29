from fractions import Fraction as F
from math import isqrt
R=F(isqrt(5*10**47),10**24)
def trig(v):return (1-v*v)/(1+v*v),2*v/(1+v*v)
tables={
'left':('.55126754','.09069383','.14204332','.14109049','.10613983','.06229786'),
'base':('.559865','.08945','.137543','.164452','.122261','.0761044'),
'right':('.57534165','.08900491','.12329481','.18347578','.13281473','.0892672'),
}
def low(name,ta):
    p,b,m,r,n,tw=map(F,tables[name]);q=1-p-m*(1+r+n)
    cw,sw=trig(tw);ca,sa=trig(ta)
    return 2*(2*R*b+p+q+m*(ca*cw+sa*sw+r*(ca+sa)+n*(ca**2-sa**2)))/(1+b)
if __name__=='__main__':
    for name in tables:
        for j in [26645,2670,2680,2690,2700,2710]:
            val=F('2.072'+str(j)[1:])
            h=[k for k in range(600,1251) if low(name,F(k,10**4))>val]
            if h:print(name,float(val),min(h),max(h))
