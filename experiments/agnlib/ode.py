"""Inexact oracles from numerical integration: Lotka--Volterra fit to the Hudson Bay data.

The residual compares log-populations of the model
    u' = alpha u - beta u v,   v' = -gamma v + delta u v,   (u, v)(0) = (u0, v0)
with the hare (u) and lynx (v) pelt records of 1900--1920 (21 years, 42 residuals). The six
parameters are optimized on the log scale. The residual is computed by integrating the state
equation with tolerance tol_F; the Jacobian by integrating the forward sensitivity equations
(14 equations) with tolerance tol_J. Loose tolerances give an inexact oracle whose value
error and slope error are controlled separately.
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares

from .methods import Oracle
from .problems import DATA, Problem


def _load():
    raw = np.loadtxt(DATA / "hudson-bay-lynx-hare.csv", delimiter=",", comments="#",
                     skiprows=3)
    t = raw[:, 0] - raw[0, 0]
    lynx, hare = raw[:, 1], raw[:, 2]
    return t, hare, lynx


class LotkaVolterra:
    def __init__(self):
        self.t, self.hare, self.lynx = _load()
        self.T = float(self.t[-1])
        self.nfev = 0  # right-hand-side evaluations of the scalar-state system (1 unit each)
        self.nfev_sens = 0  # right-hand-side evaluations of the sensitivity system

    def _state(self, theta, tol):
        al, be, ga, de, u0, v0 = np.exp(theta)

        def rhs(_, s):
            u, v = s
            return [al * u - be * u * v, -ga * v + de * u * v]

        sol = solve_ivp(rhs, (0.0, self.T), [u0, v0], t_eval=self.t, method="DOP853",
                        rtol=tol, atol=tol * 1e-3)
        self.nfev += sol.nfev
        return sol

    def residual(self, theta, tol=1e-12):
        sol = self._state(theta, tol)
        if not sol.success or sol.y.shape[1] != len(self.t) or np.any(sol.y <= 0):
            return np.full(2 * len(self.t), 1e3)
        return np.concatenate([np.log(sol.y[0]) - np.log(self.hare),
                               np.log(sol.y[1]) - np.log(self.lynx)])

    def jacobian(self, theta, tol=1e-12):
        p = np.exp(theta)
        al, be, ga, de, u0, v0 = p

        def rhs(_, z):
            u, v = z[0], z[1]
            S = z[2:].reshape(2, 6)
            A = np.array([[al - be * v, -be * u], [de * v, -ga + de * u]])
            B = np.zeros((2, 6))
            B[0, 0], B[0, 1] = u, -u * v
            B[1, 2], B[1, 3] = -v, u * v
            return np.concatenate([[al * u - be * u * v, -ga * v + de * u * v],
                                   (A @ S + B).ravel()])

        S0 = np.zeros((2, 6))
        S0[0, 4] = S0[1, 5] = 1.0
        sol = solve_ivp(rhs, (0.0, self.T), np.concatenate([[u0, v0], S0.ravel()]),
                        t_eval=self.t, method="DOP853", rtol=tol, atol=tol * 1e-3)
        self.nfev_sens += sol.nfev
        u, v = sol.y[0], sol.y[1]
        S = sol.y[2:].reshape(2, 6, -1)          # d(state)/d(parameter), parameter scale
        S = S * p[None, :, None]                 # chain rule for log-parameters
        Ju = (S[0] / u).T                        # d log u / d theta
        Jv = (S[1] / v).T
        return np.vstack([Ju, Jv])


def lotka_volterra_problem():
    lv = LotkaVolterra()
    x0 = np.log(np.array([0.5, 0.02, 1.0, 0.03, 30.0, 4.0]))
    p = Problem("Lotka-Volterra, Hudson Bay data", "norm", lambda th: lv.residual(th),
                lambda th: lv.jacobian(th), x0, meta=dict(m=42, n=6))
    best = None
    for start in (x0, np.log(np.array([0.55, 0.028, 0.8, 0.024, 33.9, 5.9]))):
        r = least_squares(p.residual, start, jac=p.jacobian, method="lm", xtol=1e-15, ftol=1e-15,
                          gtol=1e-15)
        if best is None or r.cost < best.cost:
            best = r
    p.f_ref = float(np.sqrt(2 * best.cost))
    p.meta["x_ref"] = best.x
    p.meta["lv"] = lv
    return p


class ToleranceOracle(Oracle):
    """Residuals integrated with tol_F, Jacobians with tol_J (both counted in RHS calls)."""

    def __init__(self, problem, tol_F, tol_J):
        super().__init__(problem)
        self.lv = problem.meta["lv"]
        self.tol_F, self.tol_J = tol_F, tol_J

    def _residual(self, x):
        cx, cF = self._cache
        if cx is not None and np.array_equal(cx, x):
            return cF
        F = self.lv.residual(x, self.tol_F)
        self._cache = (x.copy(), F)
        return F

    def linearize(self, x):
        self.lin += 1
        F = self._residual(x)
        J = self.lv.jacobian(x, self.tol_J)
        return self.subproblem(F, J), float(np.linalg.norm(F))

    def value(self, x):
        self.res += 1
        F = self.lv.residual(x, self.tol_F)
        self._cache = (x.copy(), F)
        return float(np.linalg.norm(F))
