"""An exact two-component budget certificate using the quaternion note's
individual CP and cost checks. Only the mixture needs the sector inequalities."""
from pathlib import Path
import sys,math,multiprocessing as mp,itertools
from fractions import Fraction as F
import importlib.util
root=Path(__file__).resolve().parents[2]
src=root/'quat'/'audit'
sys.path.insert(0,str(src))
import check as old
if not __debug__:raise ValueError("assertions required")
def load(path):
    spec=importlib.util.spec_from_file_location('another',src/'check.py')
    new=importlib.util.module_from_spec(spec);spec.loader.exec_module(new)
    new.init(path)
    return new
def norm(c):return 2*c.cap.denominator*sum(c.W)*c.B**4
def pair(ij):
    i,j=ij;count=0
    for (e,C),(f,D) in zip(old.blocks(i,j),new.blocks(i,j),strict=True):
        assert e==f
        # The universal factors in check.py are common to the two arrays.
        E=C*u+D*v
        try:
            if i==j==0:
                from corner import triangle
                count+=triangle(E)[0]
            else:count+=old.prove(E)[0]
        except AssertionError:print('FAILED',i,j,e,flush=True);raise
    return count
if __name__=='__main__':
    old.init(src/'cap.json')
    new=load(Path(sys.argv[1]))
    assert new.P==old.P and new.n==old.n and new.degree==old.degree
    w=F(sys.argv[2]);assert 0<w<1
    t=(1-w)*old.cap+w*new.cap
    rat=(1-w)*norm(new)/(w*norm(old))
    u,v=rat.numerator,rat.denominator
    jobs=list(itertools.combinations_with_replacement(range(len(old.frames)),2))
    jobs.sort(key=lambda t:(t not in [(0,0),(23,23),(8,19),(11,18),(8,18),(8,20)],sum(t)))
    print('cost',t,'weights',1-w,w,flush=True)
    n=int(sys.argv[3]) if len(sys.argv)>3 else 1
    if n==1:out=list(map(pair,jobs))
    else:
        with mp.get_context('fork').Pool(n) as pool:
            out=list(pool.imap_unordered(pair,jobs))
    assert len(out)==300
    print('PASS mixture',t,2*len(out),'sectors',sum(out),'leaves',flush=True)
