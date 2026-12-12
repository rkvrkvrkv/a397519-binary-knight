"""Run finite checks and the regression suite in isolated subprocesses."""
import pathlib
import sys
import subprocess
here=pathlib.Path(__file__).resolve().parent
for test in ['fibonacci','gaps','tree','moving','extras','matching','sequence_test','independent']:
    print('\n==',test+' ==',flush=True)
    subprocess.run([sys.executable,'-I',str(here/(test+'.py'))],cwd=here,check=True)
print('\nAll finite checks passed.')
