"""As check.py with the exact transform and cone recursion in GMP."""
import ctypes
from pathlib import Path
import check
gmp=ctypes.CDLL(str(Path(__file__).parent.resolve()/'exact.so'))
solver=gmp.solve
solver.argtypes=[ctypes.c_char_p,ctypes.POINTER(ctypes.c_int)]
solver.restype=ctypes.c_int
def exact(power):
    assert power.shape==(6,33,33)
    buf=' '.join(format(v,'x') for v in power.flat).encode('ascii')
    out=(ctypes.c_int*2)()
    if solver(buf,out)!=1: raise ArithmeticError('GMP recursion')
    return tuple(out)
if __name__=='__main__':
    check.transform_and_test=exact
    check.main()
