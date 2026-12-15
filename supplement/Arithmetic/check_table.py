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
    edges = [frozenset((a+k) % 7 for a in (0,1,3)) for k in range(7)]
    if not all(len(a & b) == 1 for a,b in combinations(edges,2)):
        raise ValueError("Intersection failure")
    if any(sum(Fraction(1,3) for e in edges if v in e) != 1 for v in range(7)):
        raise ValueError("Capacity failure")
    # All edges are triples, so the sum of capacities gives the LP upper bound.
    lp = sum(Fraction(1,3) for _ in edges)
    if lp != Fraction(7,3) or lp-1 != Fraction(4*7,21):
        raise ValueError("Gap failure")
    # For disjoint copies, both optima add. This is an arithmetic check of the example.
    print("One copy: LP =",lp,"matching = 1, gap =",lp-1)
    print("Three copies: LP =",3*lp,"matching = 3, integer gap =",int(3*lp)-3)


if __name__ == "__main__":
    table()
    fano()
