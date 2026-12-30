"""Exact and certified solvers for the prox-linear subproblems.

Two outer functions are supported.

* ``norm``: phi = Euclidean norm, g = 0. The subproblem
      min_d ||F + J d|| + (H/2) ||d||^2
  is solved through one thin SVD of J per linearization. Every curvature H and every
  three-squares level tau reuses the same factorization.
* ``abs``/``pos``: m = 1, phi = |.| or max(., 0), g = lam * ||.||_1 (lam >= 0). The subproblem
      min_d phi(r + j.d) + lam ||p + d||_1 + (H/2) ||d||^2
  is solved through its one-dimensional dual by bisection.

The x-step and the v-step of the accelerated method are the same subproblem with
different curvatures (and, for the l1 penalty, different centers p).
"""

import numpy as np
from scipy.optimize import brentq

EPS = np.finfo(float).eps


class NormSubproblem:
    """Linearization (F, J) of a Euclidean-norm residual with a reusable thin SVD."""

    def __init__(self, F, J):
        self.F = np.asarray(F, dtype=float)
        self.J = np.asarray(J, dtype=float)
        self.fnorm = float(np.linalg.norm(self.F))
        U, s, Vt = np.linalg.svd(self.J, full_matrices=False)
        keep = s > EPS * max(self.J.shape) * s.max(initial=0.0)
        self.s, self.Vt, U = s[keep], Vt[keep], U[:, keep]
        self.c = U.T @ self.F
        self.perp = float(np.linalg.norm(self.F - U @ self.c))
        if self.perp <= 16 * EPS * max(self.fnorm, 1e-300):
            self.perp = 0.0
        self.secular_solves = 0

    # ridge step with damping lam = H * tau
    def ridge(self, H, tau):
        lam = H * tau
        s, c = self.s, self.c
        coef = s * c / (s * s + lam)
        d = -self.Vt.T @ coef
        lin = float(np.hypot(self.perp, np.linalg.norm(lam * c / (s * s + lam))))
        return d, lin

    def three_squares(self, H, tau=None):
        """Three-squares step at level tau (default: the current residual norm)."""
        tau = self.fnorm if tau is None else tau
        if tau == 0.0:
            return np.zeros(self.J.shape[1]), 0.0, 0.0
        d, lin = self.ridge(H, tau)
        gap = lin * max(0.0, 1.0 - lin / tau)  # duality gap of the norm subproblem
        return d, lin, gap

    def norm_step(self, H):
        """Exact minimizer of ||F + J d|| + (H/2)||d||^2 via the secular equation."""
        if self.fnorm == 0.0:
            return np.zeros(self.J.shape[1]), 0.0
        s, c, perp = self.s, self.c, self.perp
        if perp == 0.0 and (len(s) == 0 or np.linalg.norm(H * c / (s * s)) <= 1.0):
            d = -self.Vt.T @ (c / s) if len(s) else np.zeros(self.J.shape[1])
            return d, 0.0
        self.secular_solves += 1

        def secular(t):
            if t == 0.0:
                return 1.0
            return float(np.hypot(perp / t, np.linalg.norm(H * c / (s * s + H * t)))) - 1.0

        if secular(self.fnorm) >= 0.0:  # rounding: the three-squares level is already optimal
            return self.ridge(H, self.fnorm)
        tau = brentq(secular, 0.0, self.fnorm, xtol=1e-15 * max(1.0, self.fnorm), rtol=1e-14)
        return self.ridge(H, tau)

    def certified(self, H, xi):
        """Three-squares step, refined by the secular equation if its gap exceeds xi."""
        d, lin, gap = self.three_squares(H)
        if gap <= xi:
            return d, lin, False
        d, lin = self.norm_step(H)
        return d, lin, True

    def model(self, d):
        return float(np.linalg.norm(self.F + self.J @ d))


def soft(u, t):
    return np.sign(u) * np.maximum(np.abs(u) - t, 0.0)


class AbsSubproblem:
    """Scalar residual r with gradient row j and penalty lam*||.||_1.

    The outer function is phi(u) = |u| (``outer="abs"``) or phi(u) = max(u, 0)
    (``outer="pos"``). Both are convex and 1-Lipschitz; the second is also nondecreasing,
    so for a convex residual the prox-linear model is a global minorant (r = 0).
    """

    def __init__(self, r, j, lam=0.0, outer="abs"):
        self.r = float(np.asarray(r).reshape(-1)[0])
        self.j = np.asarray(j, dtype=float).reshape(-1)
        self.lam = float(lam)
        self.outer = outer
        self.lo = -1.0 if outer == "abs" else 0.0
        self.fnorm = self.phi(self.r)
        self.jj = float(self.j @ self.j)

    def phi(self, u):
        return abs(u) if self.outer == "abs" else max(u, 0.0)

    def step(self, H, p):
        """Minimize phi(r + j.d) + lam ||p + d||_1 + (H/2)||d||^2 over d.

        By duality, phi(u) = max_{s in [lo, 1]} s u, and the minimizer is d(s*) with
        d(s) = soft(p - s j / H, lam / H) - p, where s* is the root of the nonincreasing
        function g(s) = r + j.d(s) on [lo, 1] (or an endpoint).
        """
        r, j, lam = self.r, self.j, self.lam

        def d_of(sv):
            if lam == 0.0:
                return -sv * j / H
            return soft(p - sv * j / H, lam / H) - p

        def g(sv):
            return r + j @ d_of(sv)

        if g(1.0) >= 0.0:
            return d_of(1.0)
        if g(self.lo) <= 0.0:
            return d_of(self.lo)
        if lam == 0.0:  # g is affine: closed form
            return d_of(r * H / self.jj)
        lo, hi = self.lo, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if g(mid) > 0.0:
                lo = mid
            else:
                hi = mid
        return d_of(0.5 * (lo + hi))

    def model(self, d):
        return self.phi(self.r + self.j @ d)
