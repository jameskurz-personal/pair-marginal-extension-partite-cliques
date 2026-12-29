#!/usr/bin/env python3
"""Exact checks for the paper. Uses only the standard library.

Identities are compared coefficient by coefficient in Q[a]. The finite tables
are evaluated in rational arithmetic. No floating point enters any check."""
# James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675
from fractions import Fraction as Q
from itertools import combinations, permutations, zip_longest
from math import factorial
from pathlib import Path


class Poly(tuple):
    """Q[a], constant coefficient first, with no trailing zero coefficients."""

    def __new__(cls, *coeffs):
        values = list(map(Q, coeffs))
        while values and not values[-1]:
            values.pop()
        return super().__new__(cls, values)

    def __add__(self, other):
        return Poly(*(x + y for x, y in zip_longest(self, poly(other), fillvalue=0)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * poly(other)

    def __rsub__(self, other):
        return poly(other) - self

    def __mul__(self, other):
        other = poly(other)
        result = [Q(0)] * (len(self) + len(other) - 1)
        for i, x in enumerate(self):
            for j, y in enumerate(other):
                result[i + j] += x * y
        return Poly(*result)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        p = Poly(1)
        for _ in range(n):
            p *= self
        return p

    def __truediv__(self, n):
        return self * (1 / Q(n))


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def check(name, left, right):
    difference = poly(left) - right
    if difference:
        raise ArithmeticError(f'{name}: residual coefficients {difference}')
    print(f'OK  {name}')


a = Poly(0, 1)
h, k = 1 + a, 1 - a**2
F = h * (1 - a) * (1 - 5*a + 3*a**2)
J = h**2 * a**2
p = a**2 * ((1-a)**2 + h/3)
q = a * (1-a)**2 + h*a**3/3

# Eliminate m and s (or -M and -s) from the three extremal inequalities.
c, d, e = (1-2*a)*(1-a), 1-a, h/3
check('row cancellation', 2*h*c, 2*(k-h*a)*d)
check('mean cancellation', h**2*d, 3*k*e)
check('diagonal F', c*(k-2*h*a) - d*3*h*a**2, F)
check('coupling J', 3*e*h*a**2, J)
check('forcing p', c*a**2 + d*a**3 + e*a**2, p)
check('forcing q', c*a + d*a**2 + e*a**3, q)
det, U, V = F**2 - J**2, F*p + J*q, F*q + J*p
check('inverse, first row', F*U - J*V, det*p)
check('inverse, second row', F*V - J*U, det*q)
w = a*det + 3*h*U


def certificate(name, lhs, factor, b, coeffs):
    # Each factor displayed in the paper is positive for 0 < a <= 1/b.
    if min(coeffs) <= 0:
        raise ValueError('nonpositive certificate coefficient')
    n = len(coeffs)-1
    rhs = sum(x * a**i * (1-b*a)**(n-i) for i, x in enumerate(coeffs))
    check(f'{name}, b={b}, coefficients {coeffs}', lhs, factor*rhs)


certificate('F-J', F-J, h, 7, (1, 15, 70, 94))
certificate('det-3V', det-3*V, h*(1-2*a), 7,
            (1, 30, 355, 2066, 5906, 6750, 696))
certificate('harmonic loss', a*det-(1-a*(4+7*a))*w, a**3*h**2*(1-2*a),
            7, (1, 16, 112, 512, 1204))
certificate('linear loss', a*det-(1-a*Q(9, 2))*w, a**2*h**2*(1-2*a)/2,
            13, (1, 34, 386, 1518, 656))
r = a + 4
check('harmonic step slack (r >= 4)', 2*(4*r-5) - 7*(r-1), a+1)
D = a + 2
check('graph scaling (D > 2)', 2*(D-1)**2 - (D-2)*(2*D-1), D)


def confirm(name, condition):
    if not condition:
        raise ArithmeticError(name)
    print(f'OK  {name}')


# Cleared form of the extremal inequalities, as displayed in Section 3.
left = h*(1-a)*(1-2*a)*(1-3*a)
check('cleared diagonal', left - 3*h*a**2*(1-a), F)
check('cleared forcing p', a**2*(1-2*a)*(1-a) + (1-a)*a**3 + h*a**2/3, p)
check('cleared forcing q', a*(1-2*a)*(1-a) + (1-a)*a**2 + h*a**3/3, q)
loss = w - (a + 4*a**2)*det
confirm('leading growth w/R = a + 4a^2 + O(a^3)', det[0] == 1 and not any(loss[:3]))
confirm('triangle density bound (8/7)^2 (3/2) < 2', Q(8, 7)**2 * Q(3, 2) < 2)

# Slack at the integral endpoint. Here a stands for B > 0, D = 2B+2, E = D-1/2.
D, E = 2*a + 2, 2*a + Q(3, 2)
check('slack at D: (D-1)^2 = B(2D-1) + (B+1)', (D-1)**2, a*(2*D-1) + a + 1)
check('slack at E: (E-1)^2 = B(2E-1) + 1/4', (E-1)**2, a*(2*E-1) + Q(1, 4))
check('slack at E, printed form', (2*E-1)*2, 8*a + 4)

# Uncovered edges in Barber et al., Proposition 3.1, with a = r.
# Coefficient of q after division by binom(r,2)n is 1 - binom(r,2).
check('counting for the 1/(r+1) obstruction', 1 - a*(a-1)/2, -1*(a-2)*(a+1)/2)


def harmonic(r):
    """Return the harmonic denominators (B, D, E)."""
    B = 4*r - 5 + 2*sum((Q(1, j) for j in range(3, r)), Q(0))
    return B, 2*B + 2, 2*B + Q(3, 2)


def capacity(x, r):
    return x*(1 - (r-1)*x)


R_MAX = 400
rows = {r: harmonic(r) for r in range(3, R_MAX+1)}
confirm(f'closed form of D, 3 <= r <= {R_MAX}', all(
    D == 8*r - 8 + 4*sum((Q(1, j) for j in range(3, r)), Q(0)) and D < 9*r - 8
    for r, (B, D, E) in rows.items()))
# (1-1/z)^2 > B/(B+1) is equivalent to xi > 0, without taking a square root.
confirm(f'positive slack xi at D and at E, 3 <= r <= {R_MAX}', all(
    (1 - 1/z)**2 > B/(B+1) for B, D, E in rows.values() for z in (D, E)))
mols = {r: v for r, v in rows.items() if r >= 4}
confirm(f'greedy capacity strictly increases from 1/D to 1/E, 4 <= r <= {R_MAX}', all(
    1/D < 1/E < Q(1, 2*(r-1)) and capacity(1/D, r) < capacity(1/E, r)
    for r, (B, D, E) in mols.items()))


def greedy(r, n):
    """The printed inequality q < l(n-(r-1)l) at the largest allowed load."""
    B, D, E = rows[r]
    l = n // E
    return l > n/D and capacity(1/D, r)*n*n < l*(n - (r-1)*l)


def threshold(r):
    B, D, E = rows[r]
    return -((-2*D*E) // 1)


confirm('greedy inequality with floors, 4 <= r <= 40, 500 consecutive n from 2DE', all(
    greedy(r, n) for r in range(4, 41) for n in range(threshold(r), threshold(r)+500)))
confirm(f'load bounds 8/(9(9r-8)), 1/(2(9r-8)) and 1/(10r), 4 <= r <= {R_MAX}', all(
    capacity(1/D, r) > Q(8, 9*(9*r-8)) > Q(1, 2*(9*r-8))
    and capacity(1/D, r) >= Q(1, 10*r) for r, (B, D, E) in mols.items()))
# The uniform proof of 1/(10r) needs D <= (8+2/e)(r-1) < 35r/4, that is e > 8/3.
confirm('e > 8/3 and (7/8)(4/35) = 1/10',
        sum(Q(1, factorial(j)) for j in range(5)) > Q(8, 3) and Q(7, 8)*Q(4, 35) == Q(1, 10))
confirm('limiting load constant (1/8)(1-1/8) = 7/64', Q(1, 8)*(1-Q(1, 8)) == Q(7, 64))

# Number of injections of F into a clique that place an edge of F on a fixed edge.
patterns = 0
for r in range(3, 7):
    for s in range(2, r+1):
        pairs = list(combinations(range(s), 2))
        for m in range(1, len(pairs)+1):
            edges = pairs[:m]
            count = sum({f[u], f[v]} == {0, 1}
                        for f in permutations(range(r), s) for u, v in edges)
            if count != 2*m*factorial(r-2)//factorial(r-s):
                raise ArithmeticError((r, s, m))
            patterns += 1
print(f'OK  pattern multiplicity on {patterns} cases by enumeration')

# Table 1: previous denominator 30r^2, harmonic denominator and their ratio.
table = {4: ('25.33', '18.9'), 5: ('34.33', '21.8'), 10: ('77.32', '38.8'),
         20: ('160.19', '74.9'), 50: ('403.92', '185.7'), 100: ('806.71', '371.9')}
tex = Path(__file__).resolve().parents[1] / 'paper' / 'paper.tex'
source = tex.read_text(encoding='utf-8')
for r, (den, ratio) in table.items():
    D = rows[r][1]
    gain = 30*r*r/D
    line = f'{r} & $1/{30*r*r}$ & $1/{den}$ & {ratio}\\\\'
    confirm(f'Table 1, r={r}: 30r^2/D = {gain if r <= 20 else "exact fraction"} ~ {ratio}',
            abs(D - Q(den)) <= Q(1, 200) and abs(gain - Q(ratio)) <= Q(1, 20)
            and line in source)
