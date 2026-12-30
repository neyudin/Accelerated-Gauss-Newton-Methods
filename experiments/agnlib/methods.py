"""Gauss--Newton-type methods with oracle counters.

Every method talks to the problem only through an oracle. A *linearization* returns the
pair (F(y), J(y)) packed as a prox-linear subproblem; a *value* call returns f(z) from the
residual alone. The trace records, after every iteration, the number of linearizations,
the number of residual-only evaluations, the wall-clock time and the objective value.

Methods
-------
gn        prox-linear method (modified Gauss--Newton, Nesterov 2007) with the halving and
          doubling rule for the curvature; ``mode="ts"`` gives Nesterov's three squares.
agn       Algorithm 1 of the paper (``guard="lazy"``) and Algorithm 2 (``guard="probe"``).
dp_fixed  Drusvyatskiy--Paquette (2019), Algorithm 8, fixed curvature 2L.
dp_bt     Drusvyatskiy--Paquette (2019), Algorithm 12 with Algorithm 11 (eta = alpha = 1/2).
lm        MINPACK Levenberg--Marquardt (scipy.optimize.least_squares, method="lm").
"""

import time
from dataclasses import dataclass, field

import numpy as np
from scipy.optimize import least_squares

from .subproblems import AbsSubproblem, NormSubproblem


@dataclass
class Trace:
    method: str
    lin: list = field(default_factory=list)
    res: list = field(default_factory=list)
    time: list = field(default_factory=list)
    f: list = field(default_factory=list)
    info: dict = field(default_factory=dict)

    def record(self, lin, res, t, f):
        self.lin.append(lin)
        self.res.append(res)
        self.time.append(t)
        self.f.append(f)


class Oracle:
    """Exact deterministic oracle with a one-point residual cache.

    The cache lets a linearization at a point whose residual was just computed (for example
    the accepted trial point of the previous iteration) reuse that residual.
    """

    def __init__(self, problem):
        self.p = problem
        self.lin = 0
        self.res = 0
        self._cache = (None, None)

    def _residual(self, x):
        cx, cF = self._cache
        if cx is not None and np.array_equal(cx, x):
            return cF
        F = self.p.residual(x)
        self._cache = (x.copy(), F)
        return F

    def subproblem(self, F, J):
        if self.p.kind == "norm":
            return NormSubproblem(F, J)
        return AbsSubproblem(F, J, self.p.lam, self.p.kind)

    def linearize(self, x):
        self.lin += 1
        F = self._residual(x)
        J = self.p.jacobian(x)
        return self.subproblem(F, J), self.p.value_from(F, x)

    def value(self, x):
        self.res += 1
        F = self.p.residual(x)
        self._cache = (x.copy(), F)
        return self.p.value_from(F, x)

    def allowance(self, fy):
        """Slack beta added to the descent test (zero for an exact oracle)."""
        return 0.0


def _step(p, sub, mode, H, center, xi=0.0):
    """Solve the prox-linear subproblem.

    Returns (d, upper-model value at d without the quadratic term, refined flag).
    For the norm kind, ``center`` is ignored (g = 0). For the scalar kinds, ``center`` is the
    point p in the l1 term lam ||p + d||_1.
    """
    if p.kind != "norm":
        d = sub.step(H, center)
        return d, sub.model(d) + p.lam * float(np.abs(center + d).sum()), False
    if mode == "norm":
        d, lin = sub.norm_step(H)
        return d, lin, False
    if mode == "ts":
        d, lin, _ = sub.three_squares(H)
        tau = sub.fnorm
        return d, (tau / 2 + lin * lin / (2 * tau)) if tau > 0 else 0.0, False
    if mode == "cert":
        d, lin, refined = sub.certified(H, xi)
        return d, lin, refined
    raise ValueError(mode)


def _accept(fz, model, H, d, theta, beta=0.0):
    rhs = model + (1 - theta) * H / 2 * float(d @ d) + beta
    return fz <= rhs + 1e-13 * max(1.0, abs(rhs))


def _done(p, f, tol):
    return np.isfinite(p.f_ref) and f - p.f_ref <= tol


def _backtrack(p, orc, sub, base, mode, H, theta, xi, hmax=1e30):
    """Double H until the descent test f(z) <= model(z) + (1-theta) H/2 ||z-base||^2 + beta
    holds, where beta is the oracle's allowance (zero for exact oracles)."""
    beta = orc.allowance(sub.fnorm)
    while True:
        center = base if p.kind != "norm" else None
        d, model, refined = _step(p, sub, mode, H, center, xi)
        z = base + d
        fz = orc.value(z)
        if _accept(fz, model, H, d, theta, beta) or H > hmax:
            return z, fz, d, H, refined
        H *= 2.0


def gn(p, mode="norm", H0=1.0, theta=0.0, max_lin=2000, tol=1e-10, hmin=1e-12,
       time_limit=60.0, oracle=None, name=None, shrink=2.0, keep_x=False):
    """Prox-linear method (GN) or three squares (TS) with halving and doubling."""
    orc = oracle or Oracle(p)
    if name is None:
        name = {"norm": "GN", "ts": "TS"}[mode] if p.kind == "norm" else "GN"
    tr = Trace(name)
    x = p.x0.copy()
    t0 = time.perf_counter()
    fx = p.f(x)
    tr.record(0, 0, 0.0, fx)
    H = None
    while orc.lin < max_lin and not _done(p, fx, tol):
        sub, _ = orc.linearize(x)
        Hs = H0 if H is None else max(hmin, H / shrink)
        x, fx, _, H, _ = _backtrack(p, orc, sub, x, mode, Hs, theta, 0.0)
        tr.record(orc.lin, orc.res, time.perf_counter() - t0, fx)
        if keep_x:
            tr.info.setdefault("xs", [p.x0.copy()]).append(x.copy())
        if time.perf_counter() - t0 > time_limit or not np.isfinite(fx):
            break
    tr.info["x"] = x
    return tr


def agn(p, mode="norm", guard="lazy", H0=1.0, theta=0.0, max_lin=2000, tol=1e-10,
        hmin=1e-12, time_limit=60.0, name=None, xi_scale=1e-2, oracle=None, shrink=2.0,
        keep_x=False):
    """Accelerated Gauss--Newton method.

    guard = "lazy"  : Algorithm 1. Linearize at x_{k-1} as well when f(y_k) > f(x_{k-1}) and
                      keep the better of the two trial points; the momentum is never reset.
    guard = "probe" : Algorithm 2. Evaluate the residual at y_k first; if f(y_k) > f(x_{k-1}),
                      restart (y_k = x_{k-1}, v = x_{k-1}, k = 1). One linearization per step.
    guard = "none"  : no safeguard (for ablations only).
    mode            : "norm" (exact norm model), "ts" (three squares), "cert" (certified).
    """
    orc = oracle or Oracle(p)
    base = {"norm": "AGN", "ts": "ATS", "cert": "C-ATS"}[mode]
    label = name or (base + ("-R" if guard == "probe" else ""))
    tr = Trace(label)
    x = p.x0.copy()
    v = x.copy()
    t0 = time.perf_counter()
    fx = p.f(x)
    tr.record(0, 0, 0.0, fx)
    H = None          # last accepted curvature of the y-step
    Hg = None         # last accepted curvature of the guard step
    M = 0.0           # running maximum of accepted curvatures (auxiliary sequence)
    k = 0
    guards = refinements = restarts = 0
    while orc.lin < max_lin and not _done(p, fx, tol):
        k += 1
        a = 2.0 / (k + 1)
        y = x if k == 1 else (1 - a) * x + a * v
        if guard == "probe" and k > 1 and orc.value(y) > fx:
            restarts += 1
            k, a, y, M, v = 1, 1.0, x, 0.0, x.copy()
        sub, fy = orc.linearize(y)
        Hs = H0 if H is None else max(hmin, H / shrink)
        xi = xi_scale * fy * a**3
        z, fz, d, H, ref = _backtrack(p, orc, sub, y, mode, Hs, theta, xi)
        refinements += ref
        M = max(M, H)
        if M == H and (p.kind == "norm" or p.lam == 0.0):
            dv = d
        else:
            center = a * v if p.kind != "norm" else None
            dv, _, ref = _step(p, sub, mode, M, center, xi)
            refinements += ref
        v_new = v + dv / a
        if guard == "lazy" and fy > fx:
            guards += 1
            subx, _ = orc.linearize(x)
            Hgs = H if Hg is None else max(hmin, Hg / shrink)
            w, fw, _, Hg, ref = _backtrack(p, orc, subx, x, mode, Hgs, theta, xi)
            refinements += ref
            if fw < fz:
                z, fz = w, fw
        x, fx, v = z, fz, v_new
        tr.record(orc.lin, orc.res, time.perf_counter() - t0, fx)
        if keep_x:
            tr.info.setdefault("xs", [p.x0.copy()]).append(x.copy())
        if time.perf_counter() - t0 > time_limit or not np.isfinite(fx):
            break
    tr.info.update(x=x, guards=guards, refinements=refinements, restarts=restarts)
    return tr


def dp_fixed(p, mu=None, max_lin=2000, tol=1e-10, time_limit=60.0, oracle=None):
    """Drusvyatskiy--Paquette (2019), Algorithm 8, with the fixed curvature mu = 2L."""
    orc = oracle or Oracle(p)
    tr = Trace("APL-8")
    H = 2.0 * p.L if mu is None else mu
    x = p.x0.copy()
    v = x.copy()
    t0 = time.perf_counter()
    fx = p.f(x)
    tr.record(0, 0, 0.0, fx)
    k = 0
    while orc.lin < max_lin and not _done(p, fx, tol):
        k += 1
        a = 2.0 / (k + 1)
        y = (1 - a) * x + a * v
        sub, _ = orc.linearize(y)
        center = y if p.kind != "norm" else None
        d, _, _ = _step(p, sub, "norm", H, center)
        if p.kind == "norm" or p.lam == 0.0:
            dv = d
        else:
            dv = _step(p, sub, "norm", H, a * v)[0]
        x = y + d
        v = v + dv / a
        fx = orc.value(x)
        tr.record(orc.lin, orc.res, time.perf_counter() - t0, fx)
        if not np.isfinite(fx) or time.perf_counter() - t0 > time_limit:
            break
    tr.info["x"] = x
    return tr


def dp_bt(p, H0=1.0, alpha=0.5, max_lin=2000, tol=1e-10, time_limit=60.0, oracle=None):
    """Drusvyatskiy--Paquette (2019), Algorithm 12 with the backtracking of Algorithm 11.

    The step uses the curvature mu = 1/(alpha t), the test uses 1/t = alpha mu, and t only
    decreases (t <- eta t with eta = 1/2), so the curvature never decreases.
    """
    orc = oracle or Oracle(p)
    tr = Trace("APL-12")
    x = p.x0.copy()
    v = x.copy()
    t0 = time.perf_counter()
    fx = p.f(x)
    tr.record(0, 0, 0.0, fx)
    H = H0
    k = 0
    while orc.lin < max_lin and not _done(p, fx, tol):
        k += 1
        a = 2.0 / (k + 1)
        y = (1 - a) * x + a * v
        sub, _ = orc.linearize(y)
        z, fz, d, H, _ = _backtrack(p, orc, sub, y, "norm", H, 1 - alpha, 0.0)
        if p.kind == "norm" or p.lam == 0.0:
            dv = d
        else:
            dv = _step(p, sub, "norm", H, a * v)[0]
        x, fx = z, fz
        v = v + dv / a
        tr.record(orc.lin, orc.res, time.perf_counter() - t0, fx)
        if time.perf_counter() - t0 > time_limit or not np.isfinite(fx):
            break
    tr.info["x"] = x
    return tr


def lm(p, max_lin=2000, time_limit=60.0):
    """MINPACK Levenberg--Marquardt with analytic Jacobian (norm residuals only).

    The trace records the best residual norm seen so far after every residual evaluation,
    with the number of Jacobian evaluations as the linearization count.
    """
    tr = Trace("LM")
    counts = {"jac": 0, "fun": 0, "best": np.inf}
    t0 = time.perf_counter()
    tr.record(0, 0, 0.0, p.f(p.x0))

    class _Stop(Exception):
        pass

    def fun(x):
        if counts["jac"] >= max_lin or time.perf_counter() - t0 > time_limit:
            raise _Stop
        F = p.residual(x)
        counts["fun"] += 1
        val = float(np.linalg.norm(F))
        counts["best"] = min(counts["best"], val)
        tr.record(counts["jac"], counts["fun"], time.perf_counter() - t0, counts["best"])
        return F

    def jac(x):
        counts["jac"] += 1
        return p.jacobian(x)

    try:
        least_squares(fun, p.x0.copy(), jac=jac, method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15,
                      max_nfev=100 * max_lin)
    except _Stop:
        pass
    return tr


def first_hit(tr, target):
    """(linearizations, residual evaluations, seconds) when f first drops to target."""
    for lin, res, t, f in zip(tr.lin, tr.res, tr.time, tr.f):
        if f <= target:
            return lin, res, t
    return None
