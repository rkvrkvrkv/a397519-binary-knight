"""Generate three deterministic software fixtures, with no experimental data."""
import csv, subprocess, sys
from pathlib import Path
import qutrit as q
def data(tag,A):
    from fractions import Fraction
    goal=[A(i,j,x,y)*q.W[i]*q.W[j]*440000 for i,j,x,y in q.triples]
    assert sum(goal)==440000
    floor=[a.numerator//a.denominator for a in goal]
    for k in sorted(range(64),key=lambda j:floor[j]-goal[j])[:440000-sum(floor)]:floor[k]+=1
    with open(tag+'.csv','w',newline='') as stream:
        r=csv.writer(stream)
        r.writerow(['i','j','x','y','count'])
        for (i,j,x,y),v in zip(q.triples,floor):r.writerow([i+1,j+1,x,y,v])
    z=subprocess.check_output([sys.executable,'-B','qutrit.py','--counts',tag+'.csv'],text=True)
    print(tag,*z.strip().splitlines()[-3:],sep='\n')
    assert z.strip().endswith("True" if tag=='synthetic-ideal' else "False")
    if tag=='synthetic-null':
        invalid=Path('incomplete-test.csv')
        assert not invalid.exists()
        try:
            invalid.write_text(Path(tag+'.csv').read_text().splitlines(keepends=True)[0])
            p=subprocess.run([sys.executable,'-B','qutrit.py','--counts',str(invalid)],capture_output=True)
            assert p.returncode!=0 and b'64 distinct count rows' in p.stderr
        finally:invalid.unlink()
data('synthetic-ideal',q.ideal)
word=[1,1,0,1]
data('synthetic-null',lambda i,j,x,y: int(word[i]==x and word[j]==y))
data('synthetic-uniform',lambda i,j,x,y:q.Q(1,4))

