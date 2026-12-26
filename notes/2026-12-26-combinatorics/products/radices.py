#!/usr/bin/env python3
"""Integer checks and reproducible examples for README.md. Python 3.9+."""
import argparse
from collections import Counter
from itertools import product
import json
from math import comb, isqrt, prod
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("Failed arithmetic or combinatorial check")


def ceildiv(n, d):
    return -((-n) // d)


def ordered_count(exps):
    """H_m from the triangular system in section 8."""
    f = [0]
    for l in range(1, sum(exps) + 1):
        weak = prod(comb(e + l - 1, e) for e in exps)
        f.append(weak - sum(comb(l, i) * f[i] for i in range(1, l)))
        check(f[-1] > 0)
    return 2 * sum(f)


def examples():
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    rows = []
    for exps in ((2, 1), (3, 2, 1), (4, 2, 1), (5, 3, 1, 1), (7, 3, 2, 1),
                 (9, 4, 2, 1), (10, 5, 2, 1, 1), (16, 6, 3, 2, 1),
                 (24, 9, 4, 2, 1, 1), (50, 20, 7, 4, 2, 1, 1),
                 (100, 43, 15, 8, 4, 3, 2, 2, 1), (180, 68, 26, 12, 5, 4, 2, 2, 1, 1)):
        m = prod(p**e for p, e in zip(bases, exps))
        H = ordered_count(exps)
        if exps == (24, 9, 4, 2, 1, 1):
            check(H * H > m**3)
        rows.append(dict(exps=exps, m=m, H=H))
    return rows


def rho_interval():
    """Exact dyadic bounds for rho via fixed-point arithmetic and tail integrals."""
    P, bits, N = 10**24, 24, 8192
    B = 1 << bits

    def bounds(a):
        def power(d):
            x = lo = P // d
            y = hi = ceildiv(P, d)
            for i in reversed(range(bits)):
                x = isqrt(x * P)
                y = 1 + isqrt(y * P - 1)
                if a >> i & 1:
                    lo = lo * x // P
                    hi = ceildiv(hi * y, P)
            return lo, hi

        lo = hi = 0
        for d in range(2, N + 1):
            x, y = power(d)
            lo += x
            hi += y
        lo += power(N + 1)[0] * (N + 1) * B // a
        hi += ceildiv(power(N)[1] * N * B, a)
        return dict(sigma_numerator=B + a, lower=lo, upper=hi)

    low = bounds(ceildiv(728647 * B, 10**6))
    high = bounds(728648 * B // 10**6)
    check(low["lower"] > P > high["upper"])
    return dict(N=N, scale=P, denominator=B, low=low, high=high)


def factorizations(m):
    if m == 1:
        yield ()
    for b in range(2, m + 1):
        if m % b == 0:
            for rest in factorizations(m // b):
                yield (b,) + rest


def recover(m, A, B):
    A, B = set(A), set(B)
    seq, colors = [], []
    while m > 1:
        check((1 in A) != (1 in B))
        first = int(1 in B)
        radix = min((A if first else B) - {0}, default=m)
        check(m % radix == 0 and radix > 1)
        seq.append(radix)
        colors.append(first)
        A, B = ({x // radix for x in D} for D in (A, B))
        m //= radix
    check(A == B == {0})
    return tuple(seq), tuple(colors)


def letters(m):
    rows, seen = [], set()
    for seq in factorizations(m):
        for first in (0, 1):
            sets = [[0], [0]]
            colors = tuple((first + i) % 2 for i in range(len(seq)))
            place = 1
            for color, b in zip(colors, seq):
                sets[color] = [x + digit * place
                               for digit in range(b) for x in sets[color]]
                place *= b
            A, B = sets
            check(recover(m, A, B) == (seq, colors))
            check(sorted(a + b for a in A for b in B) == list(range(m)))
            delta = [b for j, b in sorted((a + b, b) for a in A for b in B)]
            check(A == [j for j, v in enumerate(delta) if v == 0])
            check(B == [j for j, v in enumerate(delta) if v == j])
            check(tuple(delta) not in seen)
            seen.add(tuple(delta))
            rows.append(dict(radices=seq, first="AB"[first], A=A, B=B,
                             delta=delta, w=delta[-1]))
    check(Counter(r["w"] for r in rows) ==
          Counter(m - 1 - r["w"] for r in rows))
    return rows


def weight_tests(limit):
    """Test distributions for first color A via the first two radices."""
    prev = [None, Counter({0: 1})]
    words = 0
    best = (0, 0, 0)
    for m in range(2, limit + 1):
        direct = Counter()
        for seq in factorizations(m):
            w = sum((seq[i] - 1) * prod(seq[:i])
                    for i in range(1, len(seq), 2))
            direct[w] += 1
            words += 1
            if seq[:2] == (2, 2):
                check(w % 4 == 2)
            if seq[:2] == (4, 2):
                check(w % 8 == 4)
        rec = Counter({0: 1})
        for b in range(2, m // 2 + 1):
            if m % b:
                continue
            for c in range(2, m // b + 1):
                if m % (b * c):
                    continue
                for v, count in prev[m // (b * c)].items():
                    rec[b * (c - 1) + b * c * v] += count
        check(direct == rec)
        prev.append(rec)
        for w, count in direct.items():
            best = max(best, (count, m, w))
    return dict(limit=limit, words=words, max_count=best[0],
                example_m=best[1], example_w=best[2])


def powers(E):
    return sum(1 << (2 * e) for e in E)


def word(x, length):
    # The high bit in every base-4 digit must be set.
    mask = 2 * ((1 << (2 * length)) - 1) // 3
    check(x.bit_length() == 2 * length and x & mask == mask)


def ends(x, length, h):
    k = 2 * (h + 1)
    return x >> (2 * length - k), x & ((1 << k) - 1)


def carry_tests():
    tested = 0
    for h in range(6):
        for free in range(1, 5):
            L = 2 * h + 1 + free
            for middle in product("23", repeat=free):
                x = int("3"*h + "".join(middle) + "2"*h + "3", 4)
                for s in product(range(h + 1), repeat=3):
                    e = [0]
                    for v in s:
                        e.append(e[-1] + L - v)
                    y = x * powers(e)
                    word(y, L + e[-1])
                    check(ends(x, L, h) == ends(y, L + e[-1], h))
                    tested += 1
    return tested


def minimum(m, t):
    q, u = m - 1, t // 2
    W = q * (1 + isqrt(u - 1))
    h0 = 2 * W + 3 * q + 2
    return 8 * h0 * m**t, W, h0


def parameters(m, t, k):
    threshold, W, h0 = minimum(m, t)
    check(m >= 2 and t >= 2 and t % 2 == 0 and k >= threshold)
    q, Q = m - 1, m**t
    J = k // (Q * 32 * m)
    B, h = W + q + J + 1, h0 + (m + 1) * J
    C = q * sum((i*q//2) * m**(t-1-i) for i in range(t)) + t*q//2
    check(0 <= 2*C <= Q - 1 and C % q == 0)
    a = k + (Q-1)*B - C
    n0 = ceildiv(a, Q)
    n0 += (k - n0) % q
    check((n0-q)*Q < a <= n0*Q)
    check((n0-2*h-2)*2*Q >= k)
    Delta, remainder = divmod(Q*n0 - a, q)
    check(0 <= Delta < Q and remainder == 0)
    beta = [Delta // m**(t-1-i) % m for i in range(t)]
    n, D = [n0], []
    for i in range(t):
        D.append(n[i] + i*q//2 - B - beta[i])
        n.append(n[i] + q*D[i])
        check(D[i] > m*J + 2*q)
        if i:
            check(D[i]-J > q*(D[i-1]+J+1))
        for T in (ceildiv(i*q, 2)-W, i*q//2+W):
            lower = n[i] + T - D[i] - J - q
            upper = n[i] + T - D[i] + m*J + q
            check(1 <= lower <= upper <= h)
    check(n[-1] + t*q//2 == k)
    check(D[0]-J >= n0-h-1)
    return dict(m=m, t=t, k=k, W=W, h=h, J=J, beta=beta, n=n, D=D)


def parameter_tests():
    checked = 0
    for m in range(2, 33):
        for t in range(2, 21, 2):
            threshold = minimum(m, t)[0]
            for offset in list(range(2*m)) + [m**t-1, 10**50-1]:
                parameters(m, t, threshold + offset)
                checked += 1
    return checked


def paths(rows, m, t, W):
    for path in product(range(len(rows)), repeat=t):
        R = 0
        for i, letter in enumerate(path, 1):
            R += rows[letter]["w"]
            if abs(2*R - i*(m-1)) > 2*W:
                break
        else:
            if 2*R == t*(m-1):
                yield path


def expansion(m, d, row):
    e = [j*d + v for j, v in enumerate(row["delta"])]
    f = [j*(d+1) - v for j, v in enumerate(row["delta"])]
    F = powers(a*d for a in row["A"]) * powers(b*(d+1) for b in row["B"])
    G = powers(a*(d+1) for a in row["A"]) * powers(b*d for b in row["B"])
    check(len(e) == len(f) == m and F == powers(e) and G == powers(f))
    return F, G, e, f


def path_tests():
    out = []
    for m in (2, 3, 4, 6, 8, 12, 24, 36, 60, 72):
        rows = letters(m)
        hw = Counter(r["w"] for r in rows)
        for t in (2, 14, 50):
            W = minimum(m, t)[1]
            dp = Counter({0: 1})
            for i in range(1, t+1):
                nxt = Counter()
                for r, n in dp.items():
                    for w, a in hw.items():
                        if abs(2*(r+w)-i*(m-1)) <= 2*W:
                            nxt[r+w] += a*n
                dp = nxt
                if i == t//2:
                    survival = sum(dp.values())
                    check(4*survival >= 3*len(rows)**i)
                    joined = sum(v*v for v in dp.values())
            answer = dp[t*(m-1)//2]
            check(answer == joined and 16*W*answer >= 3*len(rows)**t)
            if len(rows)**t <= 50000:
                check(answer == sum(1 for _ in paths(rows, m, t, W)))
            out.append(dict(m=m, t=t, W=W, H=len(rows),
                            half_paths=survival, bridges=answer))
    return out


def test(m, t, extra):
    k = minimum(m, t)[0] + extra
    p = parameters(m, t, k)
    W, h, J = p["W"], p["h"], p["J"]
    n0, D = p["n"][0], p["D"]
    free = n0 - 2*h - 2
    rows = letters(m)
    bridges = list(paths(rows, m, t, W))
    check(16*W*len(bridges) >= 3*len(rows)**t)
    y0 = int("3"*(h+1) + "2"*(free+h) + "3", 4)
    products = set()
    for mid in product(range(J+1), repeat=t-1):
        z = (0,) + mid + (0,)
        ds = [D[i] + z[i+1] - z[i] for i in range(t)]
        factors = [[expansion(m, d, row) for row in rows] for d in ds]
        common = prod(powers(j*d for j in range(m)) *
                      powers(j*(d+1) for j in range(m)) for d in ds)
        for digit in ("2", "3"):
            x0 = int("3"*h + "2" + digit*free + "2"*h + "3", 4)
            goal = x0*y0*common
            check(goal not in products)
            products.add(goal)
            outputs = set()
            for path in bridges:
                x, y, lx, ly = x0, y0, n0, n0
                for i, ell in enumerate(path):
                    F, G, e, f = factors[i][ell]
                    for L, E in ((lx, e), (ly, f)):
                        check(all(1 <= L+a-b <= h for a, b in zip(E, E[1:])))
                    x, y = x*F, y*G
                    lx += e[-1]
                    ly += f[-1]
                    word(x, lx)
                    word(y, ly)
                    check(ends(x, lx, h) == ends(x0, n0, h))
                    check(ends(y, ly, h) == ends(y0, n0, h))
                check(lx == ly == k and x < y and x*y == goal)
                check(x not in outputs)
                outputs.add(x)
    check(len(products) == 2*(J+1)**(t-1))
    p.update(H=len(rows), free=free, tested_products=len(products),
             pairs_per_product=len(bridges))
    if m == 12:
        p["paths"] = bridges
    return p


def run():
    return dict(examples=examples(), rho=rho_interval(),
                letters12=letters(12), weights=weight_tests(1000),
                carries=carry_tests(), parameters=parameter_tests(),
                bridges=path_tests(),
                tests=[test(m, t, extra) for m, t, extra in (
                    (2, 2, 0), (2, 2, 501), (2, 4, 17), (2, 6, 17),
                    (3, 2, 17), (3, 4, 17), (4, 2, 17), (4, 4, 17),
                    (6, 2, 17), (8, 2, 17), (12, 2, 17))])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    file = Path(__file__).with_suffix(".json")
    data = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.write:
        file.write_text(data, encoding="utf-8")
        print("Saved", file.name)
    else:
        check(data == file.read_text(encoding="utf-8"))
        print("OK", file.name)
