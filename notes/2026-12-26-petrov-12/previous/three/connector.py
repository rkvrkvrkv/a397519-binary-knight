"""Finite cross-check for README.md. No search tables or third-party packages."""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

def board(word):
    return tuple(map(frozenset,word.split()))

def terminal(C):
    X,Y,V,W=C[:4]
    if X&Y or (X|Y)&(V|W):
        return True
    if len(V&W)==1:
        singles=X|Y|(V^W)
        return any(len(H&singles)>1 for H in C[4:])
    return False

@lru_cache(None)
def force(C,d):
    if terminal(C):
        return True
    if not d:
        return False
    for i,j in combinations(range(len(C)),2):
        A=C[i]-C[j]
        B=C[j]-C[i]
        if len(A)>len(B):
            A,B=B,A
        if not A:
            continue
        for seq in permutations(sorted(B),len(A)):
            for a,b in zip(sorted(A),seq):
                D=list(C)
                D[i]=C[i]^{a,b}
                D[j]=C[j]^{a,b}
                if force(tuple(D),d-1):
                    break
            else:
                break
        else:
            return True
    return False

def tests():
    for s in ["xab yab","xaz yac","xab yaz"]:
        yield board("x y vz wz "+s)
    for t in combinations("xyvwzabch",3):
        if len(set(t)&set("xyvwbc"))>=2:
            yield board("x y vz wz xab yac "+"".join(t))

if __name__=="__main__":
    cnt=Counter()
    for C in tests():
        if max(Counter(v for H in C for v in H).values())>3:
            raise ValueError("invalid test")
        depth=next((d for d in range(4) if force(C,d)),None)
        if depth is None:
            raise ValueError(C)
        cnt[depth]+=1
    control=board("x y vz wz xab yac")
    if force(control,3) or sum(cnt.values())!=68:
        raise ValueError((cnt,"negative control or test count"))
    print("PASS connector",sorted(cnt.items()),"negative control passed")

