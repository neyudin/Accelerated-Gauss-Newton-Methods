"""Inexact oracles with injected errors (absolute, relative and mixed).

Each residual evaluation returns F(x) + e u with a unit vector u and e = e_abs + e_rel ||F(x)||
(the relative part follows Polyak's error model: the error is proportional to the quantity
being computed). Each Jacobian evaluation returns J(x) + E with spectral norm
||E|| = eJ_abs + eJ_rel ||J(x)||. With systematic=True, u and E/||E|| are drawn once and fixed
(a bias, like a discretization error); otherwise they are fresh at every call (noise).
The descent test uses the allowance beta = 2 (e_abs + e_rel f(y)) / (1 - e_rel), the bound on
the value errors at the center and at the trial point.
"""

import numpy as np

from .methods import Oracle


class InjectedOracle(Oracle):
    def __init__(self, problem, eF=0.0, eJ=0.0, relF=0.0, relJ=0.0, seed=0, systematic=False):
        super().__init__(problem)
        self.eF, self.eJ, self.relF, self.relJ = eF, eJ, relF, relJ
        self.rng = np.random.default_rng(seed)
        self.systematic = systematic
        self._u = self._G = None

    def allowance(self, fy):
        return 2.0 * (self.eF + self.relF * fy) / (1.0 - self.relF)

    def _noisy_F(self, F):
        e = self.eF + self.relF * float(np.linalg.norm(F))
        if e == 0.0:
            return F
        if self._u is None or not self.systematic:
            u = self.rng.standard_normal(F.shape)
            self._u = u / np.linalg.norm(u)
        return F + e * self._u

    def _noisy_J(self, J):
        e = self.eJ + self.relJ * float(np.linalg.norm(J, 2))
        if e == 0.0:
            return J
        if self._G is None or not self.systematic:
            G = self.rng.standard_normal(J.shape)
            self._G = G / np.linalg.norm(G, 2)
        return J + e * self._G

    def linearize(self, x):
        self.lin += 1
        cx, cF = self._cache
        F = cF if (cx is not None and np.array_equal(cx, x)) else self._noisy_F(self.p.residual(x))
        J = self._noisy_J(self.p.jacobian(x))
        return self.subproblem(F, J), float(np.linalg.norm(F))

    def value(self, x):
        self.res += 1
        F = self._noisy_F(self.p.residual(x))
        self._cache = (x.copy(), F)
        return float(np.linalg.norm(F))
