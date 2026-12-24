"""Checks, in exact arithmetic, the numbers and inequalities of the paper (a few seconds).

The coordinates, the three tables, and the intervals of Section 5 are read from paper/main.tex and compared with exact
values, also the rounded ones. The bounds in the other inequalities are typed in below."""
import random
import re
from math import lcm
from pathlib import Path
from room import *

TEX = (Path(__file__).resolve().parent.parent / "paper" / "main.tex").read_text(encoding="utf-8")
TERM = re.compile(r"([+-]?)(?:\\t?frac(\{\d+\}|\d)(\{\d+\}|\d)|(\d+(?:\.\d+)?))(\\sq)?")


def value(t):
    """the exact number that is printed as t, for instance \\frac{85}{44}-\\frac{17}{66}\\sq"""
    t, total = re.sub(r"\\phantom-|\\,|[\s$]", "", t), q(0)
    assert t and not TERM.sub("", t), t
    for sign, num, den, dec, root in TERM.findall(t):
        z = F(dec) if dec else F(int(num.strip("{}")), int(den.strip("{}")))
        z = -z if sign == "-" else z
        total += Q5(0, z) if root else z
    return total


def rounds(z, t):
    """is the decimal number printed as t the value z, correctly rounded?"""
    t = re.sub(r"\\phantom-|[\s$]", "", t)
    return -1 <= 2 * (z - F(t)) * 10 ** len(t.partition(".")[2]) <= 1


def table(label):
    body = TEX[TEX.index(r"\label{tab:%s}" % label):]
    lines = [x.strip().removesuffix("\\\\") for x in body[:body.index(r"\end{tabular}")].splitlines()]
    return [[c.strip().strip("$") for c in x.split("&")] for x in lines if x.startswith("$K_")]


K, k, V = POCKET, {i: slope(p) for i, p in POCKET.items()}, VERTICES
n = len(V)

# ---------------------------------------------------------------- Theorem 1.1 and Section 2: the polygon
printed = {c: (value(x), value(y)) for c, x, y in re.findall(r"([LMR])=\\bigl\((.*?),\\,(.*?)\\bigr\)", TEX)}
assert printed == {"L": L, "M": M, "R": R}
line = next(x for x in TEX.splitlines() if "The four rational points" in x)
assert [(value(x), value(y)) for x, y in re.findall(r"\$\((.*?),(.*?)\)\$", line)] == RATIONAL
halls_and_slots = {c + i: tuple(map(F, v)) for c, i, *v in re.findall(r"([QS])_(\d)=\[(.*?),(.*?)\]\\times\[(.*?),(.*?)\]", TEX)}
assert halls_and_slots == HALL | {f"S{j}": (l, r, min(h, b), max(h, b)) for j, (l, r, h, b) in SLOT.items()}
a = {i: l + F(45, 2) if i <= 3 else F(43, 2) - r for i, (l, r, _, _) in K.items()}
rows = table("pockets"); assert len(rows) == 5
for i, (name, *cells) in enumerate(rows, 1):                # Table 1: the exact values and the rounded ones
    assert name == f"K_{i}" and len(cells) == 6
    for z, cell in zip((*K[i], k[i], a[i]), cells):
        exact, *approx = cell.split(r"\approx")
        assert value(exact) == z and all(rounds(z, t) for t in approx)
edges = list(zip(V, V[1:] + V[:1]))
assert n == 50 == len(set(V))
for i in range(n):                                          # horizontal and vertical edges alternate
    (u, v), (w, z) = edges[i], edges[(i + 1) % n]
    assert (u[0] == v[0]) != (u[1] == v[1]) and (u[0] == v[0]) != (w[0] == z[0])
box = [(min(a[0], b[0]), max(a[0], b[0]), min(a[1], b[1]), max(a[1], b[1])) for a, b in edges]
for i in range(n):                                          # edges meet only if they are neighbors
    for j in range(i + 1, n):
        meet = not (box[i][1] < box[j][0] or box[j][1] < box[i][0] or box[i][3] < box[j][2] or box[j][3] < box[i][2])
        assert meet == (j == i + 1 or (i, j) == (0, n - 1))
for up in (True, False):                                    # every mouth lies inside one hall edge; disjoint projections, in the printed order
    line = (SLOT[1], K[1], K[2], SLOT[3], K[4], SLOT[4]) if up else (SLOT[2], K[3], K[5], SLOT[5])
    walls = [(-24.5, -4.5, 11.5), (-4.5, 1.3, 9.4), (1.3, 23.25, 7.25)] if up else [(-24.5, -6.75, -5.4), (-6.75, 23.25, -9.25)]
    walls = [tuple(F(str(c)) for c in w) for w in walls]
    assert all((b > h) == up and any(x < l < r < y and h == z for x, y, z in walls) for l, r, h, b in line)
    assert all(s[1] < t[0] for s, t in zip(line, line[1:]))
rects = list(HALL.values()) + [(l, r, min(h, b), max(h, b)) for l, r, h, b in [*K.values(), *SLOT.values()]]
P = Polygon(V)
xs, ys = sorted({x for x, _ in V} | {x for r in rects for x in r[:2]}), sorted({y for _, y in V} | {y for r in rects for y in r[2:]})
for x0, x1 in zip(xs, xs[1:]):                              # the 50-gon is the union of the 13 rectangles, cell by cell
    for y0, y1 in zip(ys, ys[1:]):
        x, y = (x0 + x1) / 2, (y0 + y1) / 2
        assert P.contains((q(x), q(y))) == any(r[0] <= x <= r[1] and r[2] <= y <= r[3] for r in rects)
assert sum(not any(l <= x <= r and min(h, b) <= y <= max(h, b) for l, r, h, b in [*K.values(), *SLOT.values()]) for x, y in V) == 10
factor = lcm(*[c.denominator for p in V for c in p]); assert len(str(factor)) == 22
print("Section 2: a simple orthogonal polygon with 50 vertices, the union of the 13 rectangles; Table 1 is right;")
print("           the least factor that makes all coordinates integers is", factor)

# ---------------------------------------------------------------- Section 4: the guards
PAIR = {1: "LM", 2: "LM", 3: "LM", 4: "MR", 5: "MR"}
G = {"L": L, "M": M, "R": R}
decimals = re.findall(r"([LMR])=\((-?[\d.]+),(-?[\d.]+)\)", TEX)
assert [c for c, _, _ in decimals] == list(G) and all(rounds(G[c][0], x) and rounds(G[c][1], y) for c, x, y in decimals)
print("Table 2 (ratio of the left guard, ratio of the right guard, their sum):")
rows, SUM = table("rho"), {}; assert len(rows) == 5
for i, (name, left, right, total, rational) in enumerate(rows, 1):
    u, w = (ratio(G[c], K[i]) for c in PAIR[i])
    print("   pocket", i, "|", u, "|", w, "|", u + w)
    assert u > 0 and w > 0 and u + w == k[i]
    for cell, c, z in ((left, PAIR[i][0], u), (right, PAIR[i][1], w)):
        head, _, number = cell.partition("="); assert head == rf"\rho({c})" and value(number) == z
    bound, _, last = rational.partition("<"); SUM[i] = F(bound)
    assert name == f"K_{i}" and total == last == f"k_{i}"
def inside(p, r): return r[0] <= p[0] <= r[1] and r[2] <= p[1] <= r[3]
def view(slot, room): l, r, h, b = SLOT[slot]; lo, hi = room; return (l, r, min(b, lo), max(b, hi))
Rat = RATIONAL
for gl, gms, gr in ((L, [M], R), (Rat[0], [Rat[1], Rat[2]], Rat[3])):
    assert all(inside(gl, HALL[c]) for c in ("Q1", "Q2")) and inside(gr, HALL["Q3"])
    assert -2 <= gms[0][0] < F(-189, 100) and F(195, 100) < gms[0][1] <= 2      # bounds the way of g_M to the mouth of pocket 1
    for g in gms:
        assert inside(g, HALL["Q2"]) and inside(g, HALL["Q3"]) and F(-9, 2) < g[0] and inside(g, view(3, (F(-37, 4), F(47, 5))))
    assert all(inside(gl, view(j, (F(-27, 5), F(23, 2)))) for j in (1, 2)) and all(inside(gr, view(j, (F(-37, 4), F(29, 4)))) for j in (4, 5))
    for i in K:
        u, w = (gl, gms[0]) if i <= 3 else (gms[-1], gr)
        total = ratio(u, K[i]) + ratio(w, K[i])
        assert total == k[i] if gl is L else total < SUM[i] < k[i] and SUM[i] - total < F(1, 1000)
assert 2 + (F("4.5") - F("1.89")) / (F("10.4") - 2) * (F("11.5") - F("1.95")) < 5 < HALL["Q2"][3]
num, den = Q5(F("58.6"), -11), Q5(65, -12)                  # the two examples below Table 2
assert ratio(M, K[1]) == num / den == Q5(3149, F("-11.8")) / 3505 and den * Q5(65, 12) == 3505 and num * Q5(65, 12) == Q5(3149, F("-11.8"))
assert ratio(Rat[0], K[1]) == a[1] / F("11.7") and ratio(Rat[1], K[1]) == F("8.4") / F("9.5")
print("Section 4: L, M, R see everything; so do the four rational guards", ", ".join(f"({x}, {y})" for x, y in Rat))

# ---------------------------------------------------------------- Section 5: where three guards stand
yl, yh = min(y for _, y in V), max(y for _, y in V)
assert yl == F("-11.25") and yh < F("23.4") and yh - yl < 40 and all((s[1] - s[0]) / abs(s[3] - s[2]) == (F(3, 10) if i == 3 else F(1, 20)) for i, s in SLOT.items())
reach = {"wL": (F(-49, 2), F(-45, 2)), "wL'": (F(-45, 2), F(-41, 2)), "wM": (F(-11, 5), F(49, 5)), "wM'": (F(-68, 5), F(-8, 5)),
         "wR": (F(43, 2), F(47, 2)), "wR'": (F(39, 2), F(43, 2))}
W = {"wL": (F(-45, 2), F(27, 2)), "wL'": (F(-45, 2), F(-37, 5)), "wM": (F(-11, 5), F(57, 5)), "wM'": (F(-8, 5), F(57, 5)),
     "wR": (F(43, 2), F(37, 4)), "wR'": (F(43, 2), F(-45, 4))}
assert all(w in V for w in W.values())
for name, w in W.items():                                   # an interval begins at the corner and has length 20 times the width of the slot
    l, r, _, _ = next(s for s in SLOT.values() if w[0] in s[:2] and w[1] == s[3])
    assert set(reach[name]) == {w[0], w[0] + (20 if w[0] == l else -20) * (r - l)}
rows = re.findall(r"\$w_\d'?=\((.*?),(.*?)\)\$: & \$\[(.*?),(.*?)\]\$", TEX)
assert sorted(tuple(map(F, x)) for x in rows) == sorted((*W[name], *reach[name]) for name in W)
def disjoint(a, b): return reach[a][1] < reach[b][0] or reach[b][1] < reach[a][0]
assert all(disjoint(*c) for c in (("wL", "wM"), ("wM", "wR"), ("wL", "wR"), ("wL'", "wM"), ("wL'", "wR"), ("wR'", "wL"), ("wR'", "wM"),
                                  ("wM'", "wR"))) and reach["wL"][1] < reach["wM'"][0]
random.seed(1)                                              # a test of the regions against exact visibility (proves nothing)
seen = 0
for name, w in W.items():
    for _ in range(300):
        lo, hi = reach[name]
        g = (F(random.randint(-245, 232), 10) if random.random() < .5 else lo - 1 + (hi - lo + 2) * F(random.randint(0, 100), 100), F(random.randint(-112, 233), 10))
        if P.sees(g, w): seen += 1; assert lo <= g[0] <= hi
print("Section 5: the regions of the six witnesses; tested on", seen, "points that see a witness")

# ---------------------------------------------------------------- Section 6: the five conditions
lL, xR, x1, x2 = F(-45, 2), F(43, 2), F(-11, 5), F(-8, 5)
assert all(not (l <= lL <= r or l <= xR <= r or not (r < x1 or x2 < l)) for l, r, _, _ in K.values())
assert (xR - K[1][1]) / (F(23, 2) - F(-45, 4)) > F(7, 5) > 1 > k[1]                              # pocket 1: R sees nothing
assert F(23, 2) - (x1 - K[1][1]) / k[1] < F(292, 100)                                            # y < 2.92
assert F(47, 5) - a[2] / k[2] < F(37, 100) and F(-27, 5) + a[3] / k[3] > F(-195, 100)            # -1.95 < s < 0.37
assert F(29, 4) - a[4] / k[4] < F(338, 100)                                                      # e < 3.38
assert (K[4][0] - lL) / (F(29, 4) + F(195, 100)) > F(26, 10) > k[4]                              # pocket 4: L sees nothing
assert (K[5][0] - lL) / (F(37, 100) + F(37, 4)) > 3 > k[5]                                       # pocket 5: L sees nothing
assert (xR - K[3][1]) / (F(338, 100) + F(27, 5)) > F(34, 10) > k[3]                              # pocket 3: R sees nothing
assert (x2 - K[2][1]) / (F(47, 5) - F(292, 100)) < F(19, 100) < 1 < (xR - K[2][1]) / (F(47, 5) + F(45, 4))   # pocket 2: M sees more than R
print("Section 6: all inequalities hold")

# ---------------------------------------------------------------- Section 7: the wedge lemma and its three uses
def lemma_numbers(c, h, a, k, c1, h1, a1, k1, t0, x0, y0):
    A0, B0 = k - a / (h - t0), k1 - a1 / (t0 - h1)
    assert x0 - c == A0 * (h - y0) and x0 - c1 == B0 * (y0 - h1) and A0 > 0 and B0 > 0
    p, p1 = a * (h - y0) / ((h - t0) * (h - t0)), a1 * (y0 - h1) / ((t0 - h1) * (t0 - h1))
    mu = (p * B0 - p1 * A0) / (p + p1)
    C = p * p1 * (A0 + B0) / (p + p1) * (h - h1) + a * p1 * (t0 - h1) / (h - t0) + a1 * p * (h - t0) / (t0 - h1)
    for _ in range(200):                                    # the identity behind (7.4) at random points
        t = h1 + (h - h1) * F(random.randint(1, 999), 1000)
        A, B, s = k - a / (h - t), k1 - a1 / (t - h1), t - t0
        assert (B - mu) * ((A - A0) * (h - y0)) + (A + mu) * ((B - B0) * (y0 - h1)) == -C * s * s / ((h - t) * (t - h1))
    assert C > 0
    print("  ", *(dec(z) for z in (A0, B0, p, p1, mu)))
    row = rows.pop(0)[1:]                                   # the next line of Table 3
    assert len(row) == 9 and [value(z) for z in row[:4]] == [h, h1, c, c1] and all(rounds(z, t) for z, t in zip((A0, B0, p, p1, mu), row[4:]))
    return mu, C
def dec(z): return f"{float(z):.4f}"
up = {i: (K[i][1], K[i][2], a[i], k[i]) for i in (1, 2, 3)}
print("Table 3 (A(t0), B(t0), p, p', m):")
rows = table("m"); assert [x[0] for x in rows] == ["K_1,K_3", "K_2,K_3", "K_4,K_5"]
m1, C1 = lemma_numbers(*up[1], *up[3], S0, X0, Y0)
m2, C2 = lemma_numbers(*up[2], *up[3], S0, X0, Y0)
m3, C3 = lemma_numbers(-K[4][0], K[4][2], a[4], k[4], -K[5][0], K[5][2], a[5], k[5], E0, -X0, Y0)
m3 = -m3                                                    # the lemma was applied to the mirror image
print("Section 7: slopes m1, m2, m3 =", dec(m1), dec(m2), dec(m3), "| constants C =", dec(C1), dec(C2), dec(C3))
print("           m1 =", m1); print("           m2 =", m2); print("           m3 =", m3)
assert F(-856, 1000) < m1 < F(-855, 1000) and F(251, 1000) < m2 < F(252, 1000) and F(-154, 1000) < m3 < F(-153, 1000)
assert k[1] - a[1] / (F(23, 2) - F(37, 100)) > F(88, 100) > -m1                                  # A_1 > -m1
assert (x1 - K[3][1]) / (F(292, 100) + F(27, 5)) > F(76, 100) > m2                               # A_3 > m2
assert (K[5][0] - x2) / (F(292, 100) + F(37, 4)) > F(78, 100) > -m3                              # A_5 > -m3
assert m1 < m3 < m2

# ---------------------------------------------------------------- Section 8: the pocket from the guards, and the conjugates
for i in K:
    outer, z = (S0 if i <= 3 else E0), ratio(M, K[i])       # a = -v/v' and k = u + a*u'
    w = 1 / (K[i][2] - outer if K[i][3] > K[i][2] else outer - K[i][2])
    assert a[i] == -z.b / w.b and k[i] == z.a + a[i] * w.a
conj = lambda z: Q5(z.a, -z.b)
gl, gm, gr = (q(lL), conj(S0)), (conj(X0), conj(Y0)), (q(xR), conj(E0))
print("Section 8: conjugate solution: s, x, y, e =", *(dec(z) for z in (gl[1], *gm, gr[1])))
assert gm == (Q5(F(17, 4), F(11, 4)), Q5(F(-19, 4), -3)) and not P.contains(gm)
print("All checks passed.")
