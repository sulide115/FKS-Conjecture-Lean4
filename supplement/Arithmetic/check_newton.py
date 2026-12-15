"""Check the two ordered neighborhood contributions by integer arithmetic."""

from itertools import product


def times(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def Q(i):
    return i * i - i + 1


def four_C(i):
    return 6 if i == 2 else 9


def differences(i, j, tail):
    """Return L times each right-minus-left difference with denominators cleared."""
    # Every coefficient is multiplied by the same positive integer L.
    L = 4 * i * j * Q(i) * Q(j)
    Ci, Cj = four_C(i) * (L // 4), four_C(j) * (L // 4)
    Mi = L + Ci // Q(i) * (i - 1)
    Mj = L + Cj // Q(j) * (j - 1)
    assert Mi % j == Mj % i == 0
    assert Ci % (j * Q(i)) == Cj % (i * Q(j)) == 0
    a = Ci // (j * Q(i)) * i * Q(j)
    b = Cj // (i * Q(j)) * j * Q(i)
    left = [([0, Ci + Mi], [1, 1])]
    e = Mi - 2 * (Mi // j)
    if tail:
        left.append(([Ci + e], [1]))
    else:
        left.append(([0, 2 * (Ci + Mi) - 2 * (Mi // j), -(Mi // j)], [2, 1]))
        left.append(([Ci - e, e], [1]))
    right = [
        ([0, Cj + Mj], [1, 1]),
        ([-(Mj // i), 2 * (Cj + Mj) - 2 * (Mj // i)], [1, 2]),
        ([Cj], [1]),
    ]
    for (p, q), (r, s) in product(left, right):
        poly = times(times([a, b], q), s)
        for term in (times(p, s), times(r, q)):
            for n, x in enumerate(term):
                poly[n] -= x
        yield poly + [0] * (4 - len(poly))


def coefficients(P, tail):
    """Coefficients of P(2+t) or (1+t)^3 P((1+2t)/(1+t)) in ascending order."""
    a, b, c, d = P
    v1, v2 = a + b + c + d, a + 2*b + 4*c + 8*d
    d1, d2 = b + 2*c + 3*d, b + 4*c + 12*d
    if tail:
        return v2, d2, c + 6*d, d
    return v1, 3*v1 + d1, 3*v2 - d2, v2


def newton(values):
    """Forward differences at 0, the coefficients in the binomial basis."""
    result = []
    while values:
        result.append(values[0])
        values = [y - x for x, y in zip(values, values[1:])]
    return result


def values(i, j):
    # 9 polynomials on [1,2] and 6 on [2,infinity), 4 coefficients each.
    result = [v for tail in (False, True) for P in differences(i, j, tail)
              for v in coefficients(P, tail)]
    if len(result) != 60:
        raise AssertionError("incomplete endpoint list")
    return result


def main():
    # These six cones cover all i,j >= 2.  The formulas in each cone
    # have total degree at most six in the nonnegative integers a,b.
    cones = (
        lambda a, b: (3 + a + b, 3 + 2*a + b),
        lambda a, b: (3 + a, 3 + 2*a + b),
        lambda a, b: (3 + a + b, 3 + a),
        lambda a, b: (2, 3 + b),
        lambda a, b: (3 + b, 2),
        lambda a, b: (2, 2),
    )
    positive = zero = 0
    for case, make_pair in enumerate(cones):
        grid = [[values(*make_pair(a, b)) for b in range(7)] for a in range(7)]
        for n in range(60):
            rows = [newton([point[n] for point in row]) for row in grid]
            for t, column in enumerate(zip(*rows)):
                for s, coefficient in enumerate(newton(column)):
                    if coefficient < 0 or (s + t > 6 and coefficient):
                        raise AssertionError((case, n, s, t, coefficient))
                    if s + t <= 6:
                        positive += coefficient > 0
                        zero += coefficient == 0
    if positive + zero != 6 * 60 * 28:
        raise AssertionError("incomplete certificate")
    print(f"Verified all ordered pairs i,j >= 2. Newton coefficients:"
          f" {positive} positive, {zero} zero, 0 negative.")


if __name__ == "__main__":
    main()
