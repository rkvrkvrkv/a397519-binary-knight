"""Cap both folded coordinates at 13/16. Check the same upper maps at new slope."""
from corners import p,F
def check(k=F('.66325'),z=F('2.07259')):
    A=p.channels()
    grid=[p.frame(i,A) for i in range(p.knots)]
    assert p.P[-2:]==[750,1000] and p.P[0]==0
    L=p.half(15)[0]
    cap=L@L
    grid[-1]=tuple([v@cap.T for v in grid[-1][:3]]+[[tuple(v@cap.T for v in u) for u in grid[-1][-1]]])
    cnt=0
    d=z.denominator
    for i,f in enumerate(grid):
        for j in range(i,len(grid)):
            den=p.outer(f[0],grid[j][0])
            for e,V in p.blocks(f,grid[j],k):
                V*=d
                # Replace 8*k*sqrt(2)-3 by 4*k*z-1.
                V[0]+=8*2*sum(p.W)*p.D**2*((4*k.numerator*z.numerator+2*d*k.denominator)*den-8*k.numerator*d*p.rt(den))
                try:n,depth,exc=p.prove(V)
                except AssertionError:print('FAIL',i,j,e);raise
                assert not exc
                cnt+=n
        print('row',i,'leaves',cnt,flush=True)
    print('PASS',k,z)
if __name__=='__main__':check()
