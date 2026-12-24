"""The polygon, the guards, exact arithmetic in Q(sqrt 5), and exact visibility. No floating point.

Shared by the other programs. The numbers are those of Theorem 1.1 and Section 2 of the paper."""
from fractions import Fraction as F


class Q5:
    """The number a + b*sqrt(5) with rational a, b."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0): self.a, self.b = F(a), F(b)
    def __add__(self, o): o = q(o); return Q5(self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __neg__(self): return Q5(-self.a, -self.b)
    def __sub__(self, o): o = q(o); return Q5(self.a - o.a, self.b - o.b)
    def __rsub__(self, o): return q(o) - self
    def __mul__(self, o): o = q(o); return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__
    def inv(self): n = self.a**2 - 5 * self.b**2; return Q5(self.a / n, -self.b / n)
    def __truediv__(self, o): return self * q(o).inv()
    def __rtruediv__(self, o): return q(o) * self.inv()

    def sign(self):
        sa, sb = (self.a > 0) - (self.a < 0), (self.b > 0) - (self.b < 0)
        if sa == sb or sb == 0: return sa
        if sa == 0: return sb
        return sa if self.a**2 > 5 * self.b**2 else sb      # opposite signs; never equal

    def __eq__(self, o): o = q(o); return self.a == o.a and self.b == o.b
    def __hash__(self): return hash((self.a, self.b))
    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0
    def __float__(self): return float(self.a) + float(self.b) * 5**.5      # for printing only
    def __repr__(self): return f"{self.a}{'+' if self.b >= 0 else '-'}{abs(self.b)}*sqrt5" if self.b else str(self.a)


def q(v): return v if isinstance(v, Q5) else Q5(v)


# ---------------------------------------------------------------- the polygon as a union of rectangles
# the hall: (left, right, bottom, top)
HALL = {"Q1": (F(-49, 2), F(-9, 2), F(-27, 5), F(23, 2)),
        "Q2": (F(-49, 2), F(13, 10), F(-27, 5), F(47, 5)),
        "Q3": (F(-27, 4), F(93, 4), F(-37, 4), F(29, 4))}
# pockets and slots: (left l, right r, mouth level h, back level b)
POCKET = {1: (F(-6097721, 280400), F(-52, 5), F(23, 2), F(3130918, 133925)),
          2: (F(-37409, 8564), F(-14, 5), F(47, 5), F(58348, 5731)),
          3: (F(-84577, 6484), F(-43, 5), F(-27, 5), F(-124508, 17721)),
          4: (F(7, 4), F(1195, 88), F(29, 4), F(391, 30)),
          5: (F(8), F(118, 11), F(-37, 4), F(-1069, 100))}
SLOT = {1: (F(-113, 5), F(-45, 2), F(23, 2), F(27, 2)),
        2: (F(-45, 2), F(-112, 5), F(-27, 5), F(-37, 5)),
        3: (F(-11, 5), F(-8, 5), F(47, 5), F(57, 5)),
        4: (F(43, 2), F(108, 5), F(29, 4), F(37, 4)),
        5: (F(107, 5), F(43, 2), F(-37, 4), F(-45, 4))}

# the 50 vertices in boundary order, counterclockwise (the same list as in lean/AGP50/Defs.lean)
VERTICES = [tuple(map(F, p.split(","))) for p in """
-49/2,-27/5 -45/2,-27/5 -45/2,-37/5 -112/5,-37/5 -112/5,-27/5 -84577/6484,-27/5 -84577/6484,-124508/17721
-43/5,-124508/17721 -43/5,-27/5 -27/4,-27/5 -27/4,-37/4 8,-37/4 8,-1069/100 118/11,-1069/100 118/11,-37/4
107/5,-37/4 107/5,-45/4 43/2,-45/4 43/2,-37/4 93/4,-37/4 93/4,29/4 108/5,29/4 108/5,37/4 43/2,37/4 43/2,29/4
1195/88,29/4 1195/88,391/30 7/4,391/30 7/4,29/4 13/10,29/4 13/10,47/5 -8/5,47/5 -8/5,57/5 -11/5,57/5 -11/5,47/5
-14/5,47/5 -14/5,58348/5731 -37409/8564,58348/5731 -37409/8564,47/5 -9/2,47/5 -9/2,23/2 -52/5,23/2
-52/5,3130918/133925 -6097721/280400,3130918/133925 -6097721/280400,23/2 -45/2,23/2 -45/2,27/2 -113/5,27/2
-113/5,23/2 -49/2,23/2""".split()]

# ---------------------------------------------------------------- the guards
S0, E0 = Q5(-2, F(4, 5)), Q5(F(11, 4), F(-3, 5))
X0, Y0 = Q5(F(17, 4), F(-11, 4)), Q5(F(-19, 4), 3)
L, M, R = (q(F(-45, 2)), S0), (X0, Y0), (q(F(43, 2)), E0)
RATIONAL = [(F(-45, 2), F(-1, 5)), (F(-2), F(2)), (F(-9, 5), F(2)), (F(43, 2), F(7, 5))]


def ratio(g, pocket):
    """rho(g) for a guard g outside the vertical strip of the pocket; None stands for infinity"""
    l, r, h, b = pocket
    v = h - g[1] if b > h else g[1] - h
    if not v > 0: return None
    if g[0] < l: return (l - g[0]) / v
    assert g[0] > r
    return (g[0] - r) / v


def slope(pocket): l, r, h, b = pocket; return (r - l) / abs(b - h)


# ---------------------------------------------------------------- exact visibility, from the vertex list alone
class Polygon:
    def __init__(self, P):
        P = [(q(x), q(y)) for x, y in P]
        self.P, self.E = P, list(zip(P, P[1:] + P[:1]))
        self.V = [(a[0], min(a[1], b[1]), max(a[1], b[1])) for a, b in self.E if a[0] == b[0]]
        self.H = [(a[1], min(a[0], b[0]), max(a[0], b[0])) for a, b in self.E if a[1] == b[1]]

    def contains(self, p):
        x, y = p
        if any(x == c and lo <= y <= hi for c, lo, hi in self.V): return True
        if any(y == c and lo <= x <= hi for c, lo, hi in self.H): return True
        return sum(1 for c, lo, hi in self.V if c > x and lo <= y < hi) % 2 == 1

    def hits(self, p, d):
        """the parameters t > 0 at which p + t*d meets an edge that is not parallel to d"""
        T = set()
        if d[0] != 0:
            for c, lo, hi in self.V:
                t = (c - p[0]) / d[0]
                if t > 0 and lo <= p[1] + t * d[1] <= hi: T.add(t)
        if d[1] != 0:
            for c, lo, hi in self.H:
                t = (c - p[1]) / d[1]
                if t > 0 and lo <= p[0] + t * d[0] <= hi: T.add(t)
        return sorted(T)

    def sees(self, g, p):
        """is the closed segment gp contained in the closed polygon?"""
        g, p = (q(g[0]), q(g[1])), (q(p[0]), q(p[1]))
        if not (self.contains(g) and self.contains(p)): return False
        if g == p: return True
        d = (p[0] - g[0], p[1] - g[1])
        T = [q(0)] + [t for t in self.hits(g, d) if t < 1] + [q(1)]
        # between two consecutive hits the segment crosses no edge, so one point decides
        return all(self.contains((g[0] + (a + b) / 2 * d[0], g[1] + (a + b) / 2 * d[1])) for a, b in zip(T, T[1:]))

    def end_of_ray(self, p, d):
        last = q(0)
        for t in self.hits(p, d):
            m = (last + t) / 2
            if not self.contains((p[0] + m * d[0], p[1] + m * d[1])): break
            last = t
        return (p[0] + last * d[0], p[1] + last * d[1])
