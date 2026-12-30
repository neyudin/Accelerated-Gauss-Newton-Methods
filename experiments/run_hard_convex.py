"""Worst-case convex-like instance for Theorem 2 (accelerated rate) and its lower bound.

f(x) = F(x) with a scalar convex residual (phi(u) = u, m = 1, g = 0):
    F(x) = (L/4) * ( x'Ax/2 - x_1 ),   A = tridiag(-1, 2, -1),   n = 200,   x_0 = 0,
Nesterov's worst-case function. The model F(y) + <grad F(y), z - y> is a minorant, the
prox-linear step is T_H(y) = y - grad F(y)/H and the auxiliary step is v - grad F(y)/(M a).

Methods: GN (prox-linear), accelerated prox-linear with increasing curvature (no safeguard),
AGN (Algorithm 1) and AGN-R (Algorithm 2), all with H_0 = L/8 and theta = 0.
Output: results/hard_convex.json.
"""
import json
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent / "results"
OUT.mkdir(exist_ok=True)
n, L = 200, 1.0
MAX_LIN = 3000


def F(x):
    ax = 2 * x
    ax[:-1] -= x[1:]
    ax[1:] -= x[:-1]
    return L / 4 * (0.5 * x @ ax - x[0])


def grad(x):
    ax = 2 * x
    ax[:-1] -= x[1:]
    ax[1:] -= x[:-1]
    ax[0] -= 1.0
    return L / 4 * ax


idx = np.arange(1, n + 1)
x_star = 1 - idx / (n + 1)
f_star = F(x_star)
R2 = float(x_star @ x_star)


def backtrack(y, fy, gy, H):
    """Double H until F(z) <= F(y) + <g, z-y> + H/2 |z-y|^2 for z = y - g/H."""
    g2 = gy @ gy
    while True:
        z = y - gy / H
        fz = F(z)
        if fz <= fy - g2 / H + g2 / (2 * H) + 1e-15 * max(1.0, abs(fy)):
            return z, fz, H
        H *= 2


def run(method, H0=L / 8, shrink=10.0):
    x = np.zeros(n); v = x.copy(); fx = F(x)
    lin, k, H, M = 0, 0, None, 0.0
    tr = dict(lin=[0], gap=[fx - f_star])
    while lin < MAX_LIN:
        k += 1
        a = 2.0 / (k + 1)
        if method == "GN":
            y, fy = x, fx
        else:
            y = x if k == 1 else (1 - a) * x + a * v
            fy = fx if k == 1 else F(y)
            if method == "AGN-R" and fy > fx:
                k, a, y, fy, M, v = 1, 1.0, x, fx, 0.0, x.copy()
        gy = grad(y); lin += 1
        Hs = H0 if H is None else (H if method == "APL" else H / shrink)
        z, fz, H = backtrack(y, fy, gy, Hs)
        if method != "GN":
            M = max(M, H)
            v = v - gy / (M * a)
            if method == "AGN" and fy > fx:           # guard: plain step from x_{k-1}
                gx = grad(x); lin += 1
                w, fw, _ = backtrack(x, fx, gx, H / shrink)
                if fw < fz:
                    z, fz = w, fw
        x, fx = z, fz
        tr["lin"].append(lin); tr["gap"].append(fx - f_star)
    return tr


res = dict(n=n, L=L, R2=R2, f_star=f_star, traces={m: run(m) for m in ("GN", "APL", "AGN", "AGN-R")})
with open(OUT / "hard_convex.json", "w") as fh:
    json.dump(res, fh)
for m, t in res["traces"].items():
    g = np.array(t["gap"]); l = np.array(t["lin"])
    print(f"{m:6s} gap after 30/100/300/1000/3000 linearizations:",
          [float(f"{g[min(np.searchsorted(l, q), len(g) - 1)]:.2e}") for q in (30, 100, 300, 1000, 2999)])
print("R^2 =", R2)
