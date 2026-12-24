"""Writes the two figure files paper/figs/fig_polygon.tex and paper/figs/fig_local.tex.

Drawing only, so floating point is used. Usage: python3 programs/figures.py"""
import os
from room import *

FIGS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "figs")
f = float
def pt(x, y): return f"({x:.3f},{y:.3f})"
def path(ps, close=False): return " -- ".join(pt(*p) for p in ps) + (" -- cycle" if close else "")

# ---------------------------------------------------------------- Figure 1: the whole polygon
S = 0.33                                                     # centimeters per unit
WIDE = 0.45                                                  # drawn width of the four thin slots (true width 1/10)
moved = {F(-113, 5): F(-45, 2) - F(45, 100), F(-112, 5): F(-45, 2) + F(45, 100), F(108, 5): F(43, 2) + F(45, 100), F(107, 5): F(43, 2) - F(45, 100)}
def P2(x, y): return (f(moved.get(x, x)) * S, f(y) * S) if isinstance(x, F) else (f(x) * S, f(y) * S)
out = [r"% written by programs/figures.py; do not edit", r"\begin{figure}[t]", r"\centering", r"\begin{tikzpicture}"]
poly = path([P2(x, y) for x, y in VERTICES], True)
out.append(rf"\fill[lightq] {poly};")
gL, gM, gR = (P2(f(g[0]), f(g[1])) for g in (L, M, R))
# the lines on which L and R have to stand, the strip of M
out.append(rf"\fill[darkq] {path([P2(F(-11,5), F(-37,4)), P2(F(-8,5), F(-37,4)), P2(F(-8,5), F(57,5)), P2(F(-11,5), F(57,5))], True)};")
out.append(rf"\draw[link] {path([P2(F(-45,2), F(-37,5)), P2(F(-45,2), F(27,2))])};")
out.append(rf"\draw[link] {path([P2(F(43,2), F(-45,4)), P2(F(43,2), F(37,4))])};")
ends = []
for i, (l, r, h, b) in POCKET.items():
    left, right = (L, M) if i <= 3 else (M, R)
    u = l + ratio(left, POCKET[i]) * abs(b - h)              # where both sight lines meet the back wall
    assert u == r - ratio(right, POCKET[i]) * abs(b - h)
    t = P2(f(u), f(b)); ends.append(t)
    for g in (left, right):
        out.append(rf"\draw[sight] {path([P2(f(g[0]), f(g[1])), t])};")
out.append(rf"\draw[wall] {poly};")
for t in ends: out.append(rf"\node[wc] at {pt(*t)} {{}};")
for g, name, where in ((gL, "L", "above left=-1pt and 1pt"), (gM, "M", "left=3pt"), (gR, "R", "right=2pt")):
    out.append(rf"\node[bc] at {pt(*g)} {{}};"); out.append(rf"\node[lab,{where}] at {pt(*g)} {{${name}$}};")
for i, (l, r, h, b) in POCKET.items():
    x, y = P2(f(l + r) / 2, f(b)); out.append(rf"\node[lab,{'above' if b > h else 'below'}=1pt] at {pt(x, y)} {{$K_{i}$}};")
for i, (l, r, h, b) in SLOT.items():
    x, y = P2(l, b)[0] / 2 + P2(r, b)[0] / 2, f(b) * S
    out.append(rf"\node[lab,{'above' if b > h else 'below'}=1pt] at {pt(x, y)} {{$S_{i}$}};")
out += [r"\end{tikzpicture}",
        r"\caption{The polygon $P$ with its only guard set of three guards. In each of the five pockets $K_1,\dots,K_5$, the lines of sight of two guards past the two"
        r" corners at the mouth meet on the back wall (white dots), so any loss at one guard has to be made up by the other. The slots $S_1,S_2$ and $S_4,S_5$ force $L$ and $R$ onto the dashed lines, and $S_3$ keeps"
        r" $M$ in the dark strip. The slots $S_1,S_2,S_4,S_5$ are drawn wider than they are; everything else is to scale.}\label{fig:polygon}", r"\end{figure}"]
open(os.path.join(FIGS, "fig_polygon.tex"), "w").write("\n".join(out) + "\n")

# ---------------------------------------------------------------- Figure 2: a pocket; the neighborhood of M
out = [r"% written by programs/figures.py; do not edit", r"\begin{figure}[t]", r"\centering", r"\begin{tikzpicture}"]
# (a) a pocket with the two bounds
l, r, h, b = 2.0, 5.2, 2.75, 4.25
g1, g2 = (0.6, 0.55), (6.6, 0.2)
u1 = l + (l - g1[0]) / (h - g1[1]) * (b - h); u2 = r - (g2[0] - r) / (h - g2[1]) * (b - h)
w = 7.3
out.append(rf"\fill[lightq] {path([(0,-.35),(w,-.35),(w,h),(r,h),(r,b),(l,b),(l,h),(0,h)], True)};")
for g, x, u, nx, nv, side in ((g1, l, u1, "l-x", "v", "right"), (g2, r, u2, "x'-r", "v'", "left")):
    out.append(rf"\draw[dim] {pt(*g)} -- {pt(x, g[1])} node[slab,midway,below=1pt] {{${nx}$}} -- {pt(x, h)} node[slab,midway,{side}] {{${nv}$}};")
    out.append(rf"\draw[sight] {path([g, (u, b)])};")
out.append(rf"\draw[wall] {path([(0,h),(l,h),(l,b),(r,b),(r,h),(w,h)])};")
out.append(rf"\draw[link] {pt(l,h)} -- {pt(r,h)} node[slab,midway,below=1pt] {{mouth}};")
out.append(rf"\node[slab,left=2pt] at {pt(l, (h + b) / 2)} {{$H$}};")
out.append(rf"\draw[dim] {pt(l + .04, b + .16)} -- {pt(u1, b + .16)} node[slab,midway,above=1pt] {{$\rho H$}};")
out.append(rf"\draw[dim] {pt(u2, b + .16)} -- {pt(r - .04, b + .16)} node[slab,midway,above=1pt] {{$\rho' H$}};")
out.append(rf"\node[bc] at {pt(*g1)} {{}}; \node[lab,left=2pt] at {pt(*g1)} {{$g$}};")
out.append(rf"\node[bc] at {pt(*g2)} {{}}; \node[lab,right=2pt] at {pt(*g2)} {{$g'$}};")
out.append(rf"\node[wc] at {pt(u1, b)} {{}}; \node[wc] at {pt(u2, b)} {{}};")
# (b) the neighborhood of M
ox, oy, sc, x0, y0 = 11.6, 1.95, 2.3, f(X0), f(Y0)
lo, hi = -1.0, 1.0                                           # range of y - y0
wl, wr = -1.0, 1.0                                           # range of x - x0
def Q(x, y): return (ox + (x - x0) * sc, oy + (y - y0) * sc)
k = {i: f(slope(p)) for i, p in POCKET.items()}
a = {i: f(p[0]) + 22.5 if i <= 3 else 21.5 - f(p[1]) for i, p in POCKET.items()}
def corner(A, c, h, B, c1, h1):                              # x-c=A(h-y), x-c1=B(y-h1)
    y = (A * h + c + B * h1 - c1) / (A + B); return (c + A * (h - y), y)
def curve(i):
    pts = []
    for j in range(-400, 401):
        t = j / 400
        if i == 13: s = f(S0) + 3 * t; p = corner(k[1] - a[1] / (11.5 - s), -10.4, 11.5, k[3] - a[3] / (s + 5.4), -8.6, -5.4)
        if i == 23: s = f(S0) + 0.8 * t; p = corner(k[2] - a[2] / (9.4 - s), -2.8, 9.4, k[3] - a[3] / (s + 5.4), -8.6, -5.4)
        if i == 45: e = f(E0) + 2.0 * t; p = corner(k[4] - a[4] / (7.25 - e), -1.75, 7.25, k[5] - a[5] / (e + 9.25), -8, -9.25); p = (-p[0], p[1])
        if lo <= p[1] - y0 <= hi and wl <= p[0] - x0 <= wr: pts.append(p)
    pts.sort(key=lambda p: p[1])
    return pts
c13, c23, c45 = curve(13), curve(23), curve(45)
for c in (c13, c23, c45): assert min(abs(p[0] - x0) + abs(p[1] - y0) for p in c) < .02
top = [p for p in c13 if p[1] >= y0]; bot = [p for p in c23 if p[1] <= y0]
def thin(ps): return ps[::max(1, len(ps) // 40)] + [ps[-1]]
def frame_left(ps): return [(x0 + wl, ps[0][1])] + ps + [(x0 + wl, ps[-1][1])]
left = [p for p in thin(bot)] + [(x0, y0)] + [p for p in thin(top)]
out.append(rf"\begin{{scope}}\clip {pt(*Q(x0 + wl, y0 + lo))} rectangle {pt(*Q(x0 + wr, y0 + hi))};")
out.append(rf"\fill[lightq] {path([Q(*p) for p in [(x0 + wl, y0 + lo)] + ([] if bot[0][1] > y0 + lo + .02 else []) + left + ([(x0 + wl, y0 + hi)] if top[-1][1] > y0 + hi - .05 else [])], True)};")
right = thin(c45)
out.append(rf"\fill[darkq] {path([Q(*p) for p in [(x0 + wr, right[0][1])] + right + [(x0 + wr, right[-1][1])]], True)};")
for c, name in ((c13, 13), (c23, 23), (c45, 45)): out.append(rf"\draw[line width=0.8pt] {path([Q(*p) for p in thin(c)])};")
sl = {13: -0.8550850, 23: 0.2515212, 45: -0.1535690}
for m in sl.values(): out.append(rf"\draw[link] {path([Q(x0 + m * lo, y0 + lo), Q(x0 + m * hi, y0 + hi)])};")
out.append(r"\end{scope}")
out.append(rf"\draw[line width=0.4pt] {pt(*Q(x0 + wl, y0 + lo))} rectangle {pt(*Q(x0 + wr, y0 + hi))};")
out.append(rf"\node[bc] at {pt(*Q(x0, y0))} {{}}; \node[lab,right=3pt] at {pt(*Q(x0, y0))} {{$M$}};")
def at_height(c, d): return min(c, key=lambda p: abs(p[1] - y0 - d))
for name, at, where in (("13", at_height(c13, .72), "above right=0pt and 1pt"), ("23", at_height(c23, -.78), "left=2pt"), ("45", at_height(c45, -.78), "right=3pt")):
    out.append(rf"\node[slab,{where}] at {pt(*Q(*at))} {{$\gamma_{{{name}}}$}};")
out += [r"\end{tikzpicture}", r"\caption{Left: a pocket with a guard on each side. The guard $g$ sees the back wall to the right of the white dot at distance $\rho H$ from the left end, $g'$ sees it to the left of the other white dot. Together they see all of it if and only if $\rho+\rho'\le k$. Right: the neighborhood of $M$. The pockets $K_1,K_2,K_3$, shared with the left guard, allow the middle guard only in the light region, and $K_4,K_5$, shared with the right guard, only in the dark region. The curves are arcs of conics; the tangents at $M$ are dashed.}\label{fig:local}", r"\end{figure}"]
open(os.path.join(FIGS, "fig_local.tex"), "w").write("\n".join(out) + "\n")
