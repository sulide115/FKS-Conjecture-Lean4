"""Exact polynomial checks for the two-edge inequality. Python 3.9+."""
from itertools import product
from collections import defaultdict


class P(dict):
    # Sparse integer polynomials in three nonnegative parameters.
    def __init__(self, x):
        if type(x) is int:
            x = {(0, 0, 0): x}
        super().__init__((k, v) for k, v in x.items() if v)

    def __add__(self, other):
        z = defaultdict(int, self)
        for k, v in P(other).items():
            z[k] += v
        return P(z)
    __radd__ = __add__

    def __mul__(self, other):
        z = defaultdict(int)
        other = P(other)
        for (a,b,c), x in self.items():
            for (d,e,f), y in other.items():
                z[a+d,b+e,c+f] += x*y
        return P(z)
    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self


X, Y, Z = (P({k: 1}) for k in ((1,0,0), (0,1,0), (0,0,1)))


def cases(i,j,a,b,H,L,lo):
    # a = 4*C_i, b = 4*C_j. Set u=L/H. The common clearing
    # factor is 4*i*j*p*q*H*D*E*F. M = 4*p*m_i, N = 4*q*m_j.
    # The right-hand side is R, and each combination on the left
    # gives one polynomial to be checked after clearing denominators.
    p, q = i*i-i+1, j*j-j+1
    M, N = 4*p+a*(i-1), 4*q+b*(j-1)
    A, B = a*p+M, b*q+N
    D, E, F = H+L, 2*H+L, H+2*L
    R = (a*i*i*q*q*H+b*j*j*p*p*L)*D*E*F
    left = [
        L*H*E*F*A*i*j*q,
        2*L*H*D*F*A*i*j*q-L*D*E*F*M*i*q,
        L*D*E*F*a*i*j*p*q,
    ]
    right = [
        L*H*E*F*B*i*j*p,
        2*L*H*D*E*B*i*j*p-H*D*E*F*N*j*p,
        (L*b*i*j*p*q+(L if lo else H-L)*N*(i-2)*j*p)*D*E*F,
    ]
    for r,s in product(range(3),repeat=2):
        if lo and s == 1:
            continue
        yield r,s,R-left[r]-right[s]


def main():
    sizes = [(P(2),P(2),6,6), (P(2),3+X,6,9), (3+X,P(2),9,6),
             (3+X,3+X+Y,9,9), (3+X+Y,3+X,9,9)]
    total = terms = 0
    for case, (i,j,a,b) in enumerate(sizes,1):
        counts = []
        for lo in (True,False):
            L = Z if lo else 1+2*Z
            H = 2+2*Z
            count = 0
            for r,s,g in cases(i,j,a,b,H,L,lo):
                g = g*(1+X+2*Y)*(1+X+2*Y)
                for monomial, coefficient in g.items():
                    if coefficient < 0:
                        raise AssertionError((case,lo,r,s,monomial,coefficient))
                terms += len(g)
                count += 1
            counts.append(count)
        if counts != [6,9]:
            raise AssertionError("incomplete comparison list")
        total += sum(counts)
        print(f"Size case {case}: {counts[0]} + {counts[1]} inequalities verified.")
    if total != 75:
        raise AssertionError("missing size cases")
    print(f"{total} polynomials, {terms} positive coefficients, 0 negative.")


if __name__ == "__main__":
    main()

