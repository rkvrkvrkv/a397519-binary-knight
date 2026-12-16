#!/usr/bin/env python3
"""Offline verification of the dated orbit collection. Use with assertions enabled."""
from argparse import ArgumentParser
import os, sys, subprocess, difflib, tempfile, hashlib
from pathlib import Path
from time import monotonic

root=Path(__file__).resolve().parent
suites={
    'overlap': {'verify_overlap':'checks.txt','transfer_checks':'transfer_checks.txt'},
    'local/checks': {'certificate':'certificate.log','examples':'examples.log',
                     'orbit_audit':'audit.log','unions':'unions.log'},
    'count/checks': {k:k+'.log' for k in ('abelian','audit','erasures','moments')},
    'boundary': {'verify':'checks.txt','parameters':'parameters.txt'},
    'channel': {'finite_example':'finite-example.json','average':'average.txt',
                'small_checks':'small-checks.json','entropy_check':'entropy-check.json'},
    'structure': {'certify':'certificate.txt','bridge_checks':'bridge_checks.txt',
                  'kernel_checks':'kernel_checks.json','constants':'constants.json',
                  'unrestricted':'unrestricted.json','check_tilts':'tilts-check.json',
                  'short_bounds':'short_bounds.json','arrays':'arrays.json',
                  'expansion':'expansion.json','optimize':'optimizer.json'}
}

def sha():
    rows=(root/'SHA256SUMS').read_text('ascii').splitlines()
    for row in rows:
        digest,name=row.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError('SHA-256 mismatch '+name)
    print('SHA-256 verified for',len(rows),'files',flush=True)

def checkpath(folder, cmd, expected):
    work=root/folder
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',
             PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0')
    out=subprocess.check_output(cmd,cwd=work,env=env)
    target=(work/expected).read_bytes()
    if out!=target:
        print(''.join(difflib.unified_diff(target.decode().splitlines(True),
                       out.decode().splitlines(True),expected,'observed'))[:1800])
        raise RuntimeError('Output mismatch '+str(work/expected))
    print('PASS',folder,Path(cmd[-1]).name,expected,flush=True)

def recount(threads):
    work=root/'channel'
    with tempfile.TemporaryDirectory() as tmp:
        for name,output in [('enumerate','enumerator.txt'),('gray','gray.txt')]:
            path=Path(tmp)/name
            subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp',
                         name+'.cpp','-o',str(path)],check=True,cwd=work)
            results=subprocess.check_output([str(path)],cwd=work,
                                            env=dict(os.environ,OMP_NUM_THREADS=str(threads)))
            if results!=(work/output).read_bytes():
                raise RuntimeError('Histogram mismatch in '+name)
            print('PASS channel',name+'.cpp',output,flush=True)

if __name__=='__main__':
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise RuntimeError('Enable Python assertions')
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--skip-hashes',action='store_true',help='Test a modified tree')
    cli.add_argument('--suite',action='append',choices=[k.split('/')[0] for k in suites])
    cli.add_argument('--recount',action='store_true',help='Also rerun both 2^36 enumerations')
    cli.add_argument('--threads',type=int,default=5)
    args=cli.parse_args()
    if args.threads<1:cli.error('threads must be positive')
    if not args.skip_hashes: sha()
    total=0
    for folder,scripts in suites.items():
        if args.suite and folder.split('/')[0] not in args.suite: continue
        for name,out in scripts.items():
            checkpath(folder,[sys.executable,'-B',name+'.py'],out)
            total+=1
    print('Matched',total,'Python outputs.',flush=True)
    if args.recount: recount(args.threads)
