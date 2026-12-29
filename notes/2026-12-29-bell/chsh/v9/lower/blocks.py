"""Audit 61 signed moments directly, including the rotated witness.
Only standard-library arithmetic. Every scalar is an interval.
"""
from rigorous import *
import itertools
from operator import mul
R=D(2).sqrt()/2
H=lambda j,k:(-1)**(j*k)
O=[[D(0)]*4 for _ in range(4)]
O[0][0]=O[3][3]=D(1)
for j,k in itertools.product(range(2),repeat=2):O[j+1][k+1]=R*H(j,k)
def tr(M):return list(zip(*M))
def dot(v,w):return sum(map(mul,v,w),zero)
def prod(a,b):return [[dot(row,col) for col in tr(b)] for row in a]
def eye():return [[D(int(i==j)) for j in range(4)] for i in range(4)]
def trig(w):return (1-w*w)/(1+w*w),2*w/(1+w*w)
def run(file,trial):
    raw=json.loads(Path(__file__).with_name(file).read_text())
    p,b,m,l,r,u,w,z,t1,t2,n,no=(I(x*(B//10**12)) for x in raw['params'])
    assert no.u==no.l==0
    q=1-p-m-l-m*r-l*u-n*m
    x=D('.98614')
    G=(1-x**2).sqrt()
    meas={};ch={}
    def qubit(label,c,s):
        meas[label]=[[zero,c,j*s,zero] for j in [1,-1]]
        for side in [0,1]:ch[label,side]=eye()
    qubit('c',R,R)
    for k,j in itertools.product(range(2),[-1,1]):
        label=('f',k,j)
        meas[label]=[[D(j*H(k,st)),zero,zero,zero] for st in [0,1]]
        U=[[zero]*4 for _ in range(4)]
        U[0][0]=D(1);U[k+1][0]=j*x;U[3][0]=G
        for side in [0,1]:ch[label,side]=U
    for i,t in enumerate([t1,t2]):
        c,s=trig(t)
        for j in range(2):
            qubit((i,j),*( (c,s) if j==0 else (s,c) ))
            if i==0 and trial:
                a=2-j
                for side in [0,1]:
                    ca,sa=trig(D('.14')*( -R if side else D(j)))
                    M=ch[(i,j),side]
                    M[a][a]=M[3][3]=ca;M[a][3]=-sa;M[3][a]=sa
    atoms=[]
    def pair(weight,A,B0,S,both):
        if both: atoms.append((weight/2,B0,A,tr(S)))
        atoms.append((weight/(1+int(both)),A,B0,S))
    pair(b,'c','c',O,False)
    for k,eps in itertools.product(range(2),[1,-1]):
        lab=('f',k,eps)
        S=[[zero]*4 for _ in range(4)]
        S[0][0]=D(1)
        for j in range(2):pair(p/8,lab,('f',j,eps*H(k,j)),S,False)
        S=[[zero]*4 for _ in range(4)]
        S[0]=[D(1),eps*R,eps*H(k,1)*R,zero]
        pair(q/4,lab,'c',S,True)
        for i,(w0,m0) in enumerate([(w,m),(z,l)]):
            c,s=trig(w0)
            for j in range(2):
                S=[[zero]*4 for _ in range(4)]
                S[0][0]=D(1)
                S[0][1+j]=eps*H(k,j)*c
                S[0][2-j]=eps*H(k,1-j)*s
                pair(m0/8,lab,(i,j),S,True)
    for i,mu in enumerate([m*r,l*u]):
        for j in range(2):pair(mu/2,'c',(i,j),O,True)
    for j,k in itertools.product(range(2),repeat=2):
        S=[[zero]*4 for _ in range(4)]
        S[0][0]=D(1);S[3][3]=D(-1)
        S[1+j][1+k]=D(H(j,k));S[2-j][2-k]=D(-H(1-j,1-k))
        pair(m*n/4,(0,j),(0,k),S,False)
    assert len(atoms)==61
    score=F=total=zero
    for mass,A,B0,S in atoms:
        pos(mass)
        total+=mass
        out=prod(prod(ch[A,0],S),tr(ch[B0,1]))
        probs=prod(prod(meas[A],S),tr(meas[B0]))
        score+=mass*(probs[0][0]+probs[0][1]+probs[1][0]-probs[1][1])
        F+=mass*sum(dot(x,y) for x,y in zip(O,out))/4
    score=score/(1+b);F=F/(1+b)
    assert total.l==total.u==(1+b).l
    if trial:
        pos(F-D('.5000111854'),score-D('2.07264365797471161677'),D('2.07264365797471161678')-score)
    else:
        pos(score-D('2.07261682935828667562384430464955130994965'),
            D('2.07261682935828667562384430464955130994967')-score)
    print(file,"score x10^54",score.l,score.u,"example F x10^54",F.l,F.u)
run('witness.json',False)
run('proposal.json',True)
