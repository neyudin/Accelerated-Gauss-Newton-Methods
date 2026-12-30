"""Self-contained Gauss-Newton step solvers used by the new experiments and checks.

norm_step(F, J, H) returns the minimizer d of  ||F + J d|| + (H/2) ||d||^2  (Euclidean norm)
together with the value ||F + J d|| of the linearized residual.
"""
import numpy as np
from scipy.optimize import brentq

EPS = np.finfo(float).eps


def norm_step(F, J, H):
    F = np.asarray(F, dtype=float)
    J = np.asarray(J, dtype=float)
    fnorm = float(np.linalg.norm(F))
    n = J.shape[1]
    if fnorm == 0.0:
        return np.zeros(n), 0.0
    U, s, Vt = np.linalg.svd(J, full_matrices=False)
    keep = s > EPS * max(J.shape) * (s.max() if s.size else 0.0)
    U, s, Vt = U[:, keep], s[keep], Vt[keep]
    c = U.T @ F
    perp = float(np.linalg.norm(F - U @ c))
    if perp <= 16 * EPS * fnorm:
        perp = 0.0

    def ridge(tau):
        lam = H * tau
        d = -Vt.T @ (s * c / (s * s + lam))
        lin = float(np.hypot(perp, np.linalg.norm(lam * c / (s * s + lam))))
        return d, lin

    # the undamped step solves the subproblem when the dual certificate has norm <= 1
    if perp == 0.0 and (s.size == 0 or np.linalg.norm(H * c / (s * s)) <= 1.0):
        d = -Vt.T @ (c / s) if s.size else np.zeros(n)
        return d, 0.0

    def secular(tau):
        return float(np.hypot(perp / tau, np.linalg.norm(H * c / (s * s + H * tau)))) - 1.0

    if secular(fnorm) >= 0.0:
        return ridge(fnorm)
    lo = fnorm * 1e-300
    while secular(lo) <= 0.0:      # cannot happen in exact arithmetic; guards rounding
        lo *= 1e-10
        if lo == 0.0:
            return ridge(fnorm * 1e-300)
    tau = brentq(secular, lo, fnorm, xtol=1e-15 * max(1.0, fnorm), rtol=1e-14)
    return ridge(tau)
