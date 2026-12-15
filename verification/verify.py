"""Independent rational and polynomial checks for the six-player example."""

import csv
import io
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
PROFILES = tuple(product((-1, 1), repeat=6))
ETA = Q(1, 128)
PRIOR = (Q(1, 2), Q(0)) * 3


def check(test, label):
    if not test:
        raise AssertionError(label)


def table_row(a):
    # On pure profiles every pair transfers +/- the same amount.
    # Compute directly from the products of signs in the three pairs.
    x, y, u, v, w, z = a
    A = x*y*(u*w+v*z)
    B = u*v*(w*x+z*y)
    C = w*z*(x*u+y*v)
    return -A, A, -B, B, -C, C


def serialize():
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow([f"a{i}" for i in range(6)] + [f"u{i}" for i in range(6)])
    for a in PROFILES:
        out.writerow(a + table_row(a))
    return buf.getvalue()


def load():
    path = HERE / "game.csv"
    check(path.read_text(encoding="ascii") == serialize(), "pure payoff data")
    with path.open(encoding="ascii") as stream:
        data = list(csv.reader(stream))[1:]
    return {tuple(map(int, r[:6])): tuple(map(int, r[6:])) for r in data}


def dev(a, i, b):
    return a[:i]+(b,)+a[i+1:]


def pure(table):
    check(len(table) == 64, "table size")
    for a, u in table.items():
        check(sum(u) == 0, "zero sum")
        check(sum(u[i]-table[dev(a, i, b)][i]
                  for i in range(6) for b in (-1, 1)) == 0, "HG")
        for i in range(6):
            check(table[dev(a, i, 1)][i] == -table[dev(a, i, -1)][i], "antisymmetry")
    print("PASS 64/64 pure profiles, 768 deviations, uniform HG and zero sum")


def expected(table, m, i, b):
    # Fix action b and integrate over independent opponents, even at the boundary.
    return sum(u[i]*prod((1+a[j]*m[j])/2 for j in range(6) if j != i)
               for a, u in table.items() if a[i] == b)


def identity(expr):
    check(sp.expand(expr) == 0, str(expr)[:160])


def symbolic(table):
    m = sp.symbols("x:6")
    field = []
    for i in range(6):
        g = sp.expand(expected(table, m, i, 1))
        identity(expected(table, m, i, -1)+g)
        field.append(g)
    x, y, u, v, w, z = m
    A, B, C = u*w+v*z, w*x+z*y, x*u+y*v
    expected_field = (-y*A, x*A, -v*B, u*B, -z*C, w*C)
    for i, (g, f) in enumerate(zip(field, expected_field)):
        identity(g-f)
        check(m[i] not in g.free_symbols, "opponents only")
        # Coefficient l1-norm bounds absolute derivatives on the unit box.
        check(sum(sum(map(abs, sp.Poly(g.diff(t), *m).coeffs())) for t in m) <= 6,
              "Lipschitz modulus")
    check(ETA <= Q(2, 2*(6+2)*2*6), "learning-rate condition")
    print("PASS 12 mixed payoff polynomials from table, Lipschitz G=6, K=1, eta=1/128")
    a, b, c = x*x+y*y, u*u+v*v, w*w+z*z
    identity(a*b*c-(a*A*A+b*B*B+c*C*C-2*A*B*C))
    identity((x-u)**2+(y-v)**2+(x-w)**2+(y-z)**2
             - ((u+w-x)**2+(v+z-y)**2+a-2*A))
    print("PASS Gram determinant and distance identity for arbitrary off-diagonal pairs")
    h, t = sp.symbols("h t")
    def evaluate(X, Y):
        return [g.xreplace(dict(zip(m, (X, Y)*3))) for g in field]
    F = evaluate(x, y)
    for i in range(0, 6, 2):
        identity(F[i]+y*a)
        identity(F[i+1]-x*a)
    X, Y = x+h*F[0], y+h*F[1]
    identity(X*X+Y*Y-a*(1+(h*a)**2))
    G = evaluate(X, Y)
    U, V = x+h*G[0], y+h*G[1]
    f = 1-t+t**2+3*t**3+t**4
    identity(U**2+V**2-a*f.subs(t, (h*a)**2))
    identity((1-f**2)-t*(1-t-3*t**2-t**3)*(1+f))
    check(sp.limit((f**-2-1)/t, t, 0) == 2, "asymptotic increment")
    print("PASS symbolic Extra-Step recurrence at arbitrary step h and limit coefficient 2")
    for name, p in [
        ("factor lower", f-1+t),
        ("factor upper", 1-t/2-f),
        ("clock lower", 1-(1+t/2)*f**2),
        ("clock upper", (1+8*t)*f**2-1),
    ]:
        # Bernstein coefficients on [0,1/16]. Each basis polynomial is nonnegative.
        poly = sp.Poly(p.subs(t, t/16), t)
        n = poly.degree()
        coeff = [sum(poly.nth(j)*sp.Rational(comb(i,j), comb(n,j))
                     for j in range(i+1)) for i in range(n+1)]
        identity(sum(v*comb(n,i)*t**i*(1-t)**(n-i)
                     for i,v in enumerate(coeff))-poly.as_expr())
        check(min(coeff) >= 0, name)
        print(f"PASS {name} on [0,1/16], {n+1} exact Bernstein coefficients, min={min(coeff)}")


def replay(table):
    def add(q, F):
        return tuple(x+ETA*y for x,y in zip(q, F))
    def choice(q):
        return tuple(max(-1, min(1, x+y)) for x,y in zip(PRIOR, q))
    def payoff(m):
        return tuple(expected(table, m, i, 1) for i in range(6))
    score = (Q(0),)*6
    for n in range(4):
        m = choice(score)
        x,y = m[:2]
        s = x*x+y*y
        check(m == (x,y)*3 and 0 < s <= Q(1,4), "base invariant")
        check(16+n*ETA**2/2 <= 1/s**2 <= 16+8*n*ETA**2, "clock")
        check(sum(abs(g)-a*g for g,a in zip(payoff(m),m)) == 3*s*(abs(x)+abs(y)), "gap")
        print(f"PASS exact base n={n}, squared-radius denominator bits={s.denominator.bit_length()}")
        if n == 3:
            break
        t = (ETA*s)**2
        lead = choice(add(score, payoff(m)))
        check(max(map(abs, lead)) < 1 and sum(a*a for a in lead[:2]) == s*(1+t), "lead")
        score = add(score, payoff(lead))
        check(sum(a*a for a in choice(score)[:2]) == s*(1-t+t**2+3*t**3+t**4), "step")


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(serialize())
    else:
        check(len(sys.argv) == 1, "unexpected arguments")
        game = load()
        pure(game)
        symbolic(game)
        replay(game)
        print("All exact checks passed.")
