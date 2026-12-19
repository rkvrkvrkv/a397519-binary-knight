"""Fresh, offline proof build with Lean 4.19.0 installed."""
import os
import subprocess as sp
import shutil
import re
from pathlib import Path
from tempfile import TemporaryDirectory
root = Path(__file__).resolve().parent
os.chdir(root)
lean = shutil.which('lean')
if not lean:
    raise SystemExit('Install Lean 4.19.0 and put lean on PATH.')
version = sp.check_output([lean, '--version'], text=True).strip()
if 'version 4.19.0,' not in version:
    raise SystemExit('Expected Lean 4.19.0, got ' + version)
print(version, flush=True)
mods = """Base Ratio Tree UBase Divisors Encode UDigits UPairs Asymptotic USum UTrim UDiff UJoint UShift ULoss UTau UUnits UOffset UTail UCount UPrefix UFibonacci UCarry UEquiv URatioPairs UBound U61Graph URate URateCuts U61Pairs UUpper61 UBinary UBridge UFixed UMain UZeroRate U61SliceRate UFixedFamily UFixedRate UVarying""".split()
with TemporaryDirectory() as tmp:
    path = Path(tmp)
    env = dict(os.environ, LEAN_PATH='.', ELAN_TOOLCHAIN='leanprover/lean4:v4.19.0')
    def run(*args, negative=False):
        # Retry an interrupted compiler process without discarding the
        # previously checked modules. Never accept a failed run.
        for attempt in range(4):
            result = sp.run([lean, '-j1', *args], cwd=path, env=env, text=True,
                            stdout=sp.PIPE, stderr=sp.STDOUT)
            if result.returncode != -9 or attempt == 3:
                break
            import time
            print('Interrupted process, retrying', args[0], flush=True)
            time.sleep(8 * (attempt + 1))
        output = result.stdout
        if negative:
            if result.returncode != 1 or 'error:' not in output or 'rfl' not in output:
                raise RuntimeError(output)
            print('PASS: negative control rejected 0 = 1 by rfl')
            return
        if result.returncode or any(x in output for x in ('warning:', 'PANIC', 'error:', 'backtrace:')):
            raise RuntimeError(str(result.returncode) + ' ' + output)
        if output:
            print(output.rstrip(), flush=True)
        return output

    for name in mods + ['Audit', 'Replay']:
        file = name + '.lean'
        src = (root / file).read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b', src) and name != 'Replay':
            raise RuntimeError('Review source ' + file)
        shutil.copyfile(root / file, path / file)
        if name in mods:
            run('-o', name + '.olean', file)
            print('PASS', name, flush=True)
    audit = run('Audit.lean')
    expected = re.findall(r'^#print axioms (\S+)', (path/'Audit.lean').read_text(), re.M)
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit)
    if [n for n,_ in found] != expected or not expected:
        raise RuntimeError('Missing audit target')
    for n, names in found:
        if set(names.split(', ')) - {'propext','Quot.sound','Classical.choice'}:
            raise RuntimeError('Unexpected axiom in ' + n)
    print('PASS', len(expected), 'dependency checks')
    (path/'Reject.lean').write_text('import UMain\nexample : (0 : Nat) = 1 := by rfl\n')
    run('Reject.lean', negative=True)
    replay = run('--run', 'Replay.lean', *mods)
    if not re.search(r'OK: [0-9]+ safe declarations in ' + str(len(mods)) + ' modules over Init$', replay):
        raise RuntimeError('Missing replay success marker')
