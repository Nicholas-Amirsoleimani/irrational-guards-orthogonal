"""A second proof that the three guards see the whole polygon, from the list of the 50 vertices alone.

The polygon is cut along the lines of sight of the guards into triangles and trapezoids. For each of these cells one
guard is found that sees all of its corners. Since the polygon has no holes, this guard sees the whole cell: for a cell
edge vw, the boundary of the triangle gvw lies in the polygon, hence so does the triangle. The areas of the cells
add up to the area of the polygon, so no cell is missing. Exact arithmetic; takes a few seconds.

With the option --nudge the guards are moved by 10^-9, one at a time, and the program shows that then something is unseen."""
import sys
from room import *

P = Polygon(VERTICES)
EDGES = [((x, lo), (x, hi)) for x, lo, hi in P.V], [((lo, y), (hi, y)) for y, lo, hi in P.H]
AREA2 = sum((a[0] * b[1] - b[0] * a[1] for a, b in P.E), q(0))


def height(s, x): a, b = s; return a[1] + (b[1] - a[1]) * (x - a[0]) / (b[0] - a[0])


def cover(guards, stop_at_first=False):
    windows, xs = [], {p[0] for p in P.P} | {g[0] for g in guards}
    for g in guards:
        for v in P.P:
            d = (v[0] - g[0], v[1] - g[1])
            if d[0] == 0 or not P.sees(g, v): continue
            e = P.end_of_ray(g, d)
            if e != v:                                       # something is hidden behind the vertex v
                windows.append((v, e) if v[0] < e[0] else (e, v)); xs |= {v[0], e[0]}
    lines = windows + EDGES[1]
    for i, s in enumerate(windows):                          # crossings become borders of vertical slabs
        for t in lines[i + 1:]:
            lo, hi = max(s[0][0], t[0][0]), min(s[1][0], t[1][0])
            if not lo < hi: continue
            u, w = height(s, lo) - height(t, lo), height(s, hi) - height(t, hi)
            if u.sign() * w.sign() < 0: xs.add(lo + (hi - lo) * u / (u - w))
    xs = sorted(xs); area2, cells, unseen = q(0), 0, 0
    for a, b in zip(xs, xs[1:]):
        m = (a + b) / 2
        here = sorted((s for s in lines if s[0][0] <= a and s[1][0] >= b), key=lambda s: height(s, m))
        for s, t in zip(here, here[1:]):
            if height(s, m) == height(t, m) or not P.contains((m, (height(s, m) + height(t, m)) / 2)): continue
            c = [(a, height(s, a)), (b, height(s, b)), (b, height(t, b)), (a, height(t, a))]
            area2 += (b - a) * (c[3][1] - c[0][1] + c[2][1] - c[1][1]); cells += 1
            if not any(all(P.sees(g, v) for v in c) for g in guards):
                unseen += 1
                if stop_at_first: return cells, unseen
    assert area2 == AREA2
    return cells, unseen


if "--nudge" not in sys.argv:
    cells, unseen = cover([L, M, R])
    print(cells, "cells, unseen:", unseen); assert unseen == 0
else:
    e = F(1, 10**9)
    for i, dx, dy in ((0, 0, e), (0, 0, -e), (1, e, 0), (1, -e, 0), (1, 0, e), (1, 0, -e), (2, 0, e), (2, 0, -e)):
        G = [L, M, R]; G[i] = (G[i][0] + dx, G[i][1] + dy)
        cells, unseen = cover(G, True)
        print("guard", "LMR"[i], "moved by", (float(dx), float(dy)), "-> something is unseen:", unseen > 0, flush=True); assert unseen
