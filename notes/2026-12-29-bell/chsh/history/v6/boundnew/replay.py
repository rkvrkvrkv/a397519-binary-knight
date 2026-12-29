"""Run all three probes from temporary copies, verifying table consistency."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from sys import executable
import ast
from candidates import tables
if not __debug__:raise RuntimeError("Enable assertions")
src=Path(__file__).resolve().parent
run([executable, str(src/'check.py')],check=True)
with TemporaryDirectory() as td:
    root=Path(td)
    solver=root/'certify'
    run(['g++','-O3','-std=c++17',str(src/'certify.cpp'),'-o',str(solver)],check=True)
    for key in ['left','base','right']:
        print(key, flush=True)
        source=src/('' if key=='base' else key)/'setup.py'
        pars=next(t for t in ast.parse(source.read_text()).body if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Tuple))
        assert tuple(ast.literal_eval(pars.value.args[1]))[:6]==tables[key]
        run([executable,str(source)],cwd=root,check=True)
        run([str(solver)],cwd=root,check=True)
