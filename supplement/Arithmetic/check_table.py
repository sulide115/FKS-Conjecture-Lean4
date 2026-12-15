"""Reproduce Table 1 in the manuscript and check the Fano examples by exact arithmetic.
Run in the same folder as check_polynomials.py using Python 3.9 or later.
"""
from fractions import Fraction
from itertools import combinations

from check_polynomials import P, X, Y, Z, cases


def table():
    bounds = [
        (P(2), P(2), 6, 6),
        (P(2), 3+X, 6, 9),
        (3+X, P(2), 9, 6),
        (3+X, 3+X+Y, 9, 9),
        (3+X+Y, 3+X, 9, 9),
    ]
    expected = [(180, 240), (540, 810), (504, 810), (1260, 1873), (1218, 1873)]
    sums = [0, 0]
    for index, data in enumerate(bounds):
        row = []
        for low, L in [(True, Z), (False, 1+2*Z)]:
            pieces = list(cases(*data, 2+2*Z, L, low))
            want = {(r, s) for r in range(3) for s in range(3) if not (low and s == 1)}
            if len(pieces) != len(want) or {(r, s) for r,s,_ in pieces} != want:
                raise ValueError("Comparison set is incomplete")
            total = 0
            for r, s, raw in pieces:
                poly = raw * (1+X+2*Y) * (1+X+2*Y)
                if any(c < 0 for c in poly.values()):
                    raise ValueError((index+1, low, r, s))
                total += sum(c > 0 for c in poly.values())
            row.append(total)
        if tuple(row) != expected[index]:
            raise ValueError(row)
        print("Range", index+1, *row, sum(row))
        sums = [a+b for a,b in zip(sums,row)]
    if sums != [3702,5606]:
        raise ValueError(sums)
    print("Total", *sums, sum(sums))


def fano():
    """Enumerate matching and nonface masks independently on up to 21 vertices."""
    from math import comb
    for k in (1, 2, 3):
        n = 7*k
        edges = [sum(1 << (7*j + (i+d) % 7) for d in (0, 1, 3))
                 for j in range(k) for i in range(7)]
        if len(set(edges)) != n or any(bin(e).count("1") != 3 for e in edges):
            raise ValueError("Incorrect Fano edge list")
        # Feasible weights 1/3 on edges and a dual cover of cost n/3 on vertices.
        for v in range(n):
            if sum(Fraction(1, 3) for e in edges if e & (1 << v)) != 1:
                raise ValueError("Capacity failure")
        for e in edges:
            if sum(Fraction(1, 3) for v in range(n) if e & (1 << v)) != 1:
                raise ValueError("Cover failure")
        # Bit s of patterns[j] tests whether subset s contains j.  Thus each
        # bitwise operation tests all 2**n subsets in parallel.
        full = (1 << (1 << n)) - 1
        patterns = [(full // ((1 << (1 << j)) + 1)) << (1 << j) for j in range(n)]
        bad = 0
        for i, j in combinations(range(n), 2):
            if edges[i] & edges[j]:
                bad |= patterns[i] & patterns[j]
        feasible = full ^ bad
        counts = [0]*(n+1)
        while feasible:
            mask = (feasible & -feasible).bit_length()-1
            counts[bin(mask).count("1")] += 1
            feasible &= feasible-1
        if counts != [comb(k, h)*7**h for h in range(k+1)] + [0]*(n-k):
            raise ValueError("Matching histogram failure")
        missing = 0
        for e in edges:
            contains = full
            for v in range(n):
                if (e >> v) & 1:
                    contains &= patterns[v]
            missing |= contains
        # A nonface is nonminimal iff a single-vertex deletion is a nonface.
        larger = 0
        for v in range(n):
            larger |= (missing & (full ^ patterns[v])) << (1 << v)
        if (missing & ~larger) != sum(1 << e for e in edges):
            raise ValueError("Minimal nonfaces mismatch")
        faces = bin(full ^ missing).count("1")
        lp = Fraction(n, 3)
        matching = max(i for i, c in enumerate(counts) if c)
        epsilon = int(lp)-matching
        if faces != 64**k or lp-matching != Fraction(4*n, 21) or epsilon != 4*k//3:
            raise ValueError("Incorrect gap")
        print(f"Fano k={k}, n={n}: faces={faces}, minimal nonfaces={n}, "
              f"matchings={counts[:k+1]}, LP={lp}, matching={matching}, "
              f"gap={lp-matching}, epsilon={epsilon}")


if __name__ == "__main__":
    table()
    fano()
