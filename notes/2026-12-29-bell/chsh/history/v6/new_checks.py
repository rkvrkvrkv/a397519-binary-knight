"""Added only in v5.1. Run separately from the original endpoint replay."""
import os,subprocess,sys,ast
from pathlib import Path
from fractions import Fraction as F
root=Path(__file__).resolve().parent
if not __debug__ or os.getenv('PYTHONOPTIMIZE','') not in ('','0'):
    raise RuntimeError('Assertions must be enabled')
os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
def check(file):
    path=root/file
    print('\nRunning',file,flush=True)
    subprocess.run([sys.executable,'-B',path.name],cwd=path.parent,check=True)
sys.path.insert(0,str(root/'boundnew'))
from candidates import tables
for file in ['priority_ratio.py','supportnew/corners.py','supportnew/bands.py','supportnew/signs.py','five/six.py',
             'massnew/oneflag.py','boundnew/replay.py']:
    check(file)
for key,f in [('left','left'),('base','majorant'),('right','right')]:
    path='free/'+f+'.py'
    code=ast.parse((root/path).read_text())
    values=ast.literal_eval(next(t for t in code.body if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Tuple)).value.args[1])
    assert tuple(map(F,values[:6]))==tuple(map(F,tables[key]))
    check(path)
print("Expanded checks complete. The mathematical derivations require separate review.")
