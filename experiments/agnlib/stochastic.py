"""Stochastic oracles and stochastic Gauss--Newton-type methods.

Model: nonlinear instrumental-variable regression estimated by the generalized method of
moments (GMM). A sample is xi = (z, w, y) with instruments z in R^q, regressors w in R^n and
outcome y = s(w' theta*) + e, where s is the softplus link and the error e is correlated
with w (endogeneity) and may be heavy-tailed. The moment map is

    F(theta) = E[ z (y - s(w' theta)) ] in R^q,      f(theta) = ||F(theta)||_2,

so F(theta*) = 0 and f* = 0 in the population (sharp outer function, f* = 0 regime).
The Jacobian samples -s'(w' theta) z w' do not involve y, so they are light-tailed even when
e is heavy-tailed: the Jacobian batch can be much smaller than the residual batch.

Settings:
* online: fresh iid batches from the population (unbounded data stream);
* finite: a fixed data set of N samples, batches drawn with or without replacement, and a
  loopless control-variate (L-SVRG/PAGE-type) estimator.

Every residual sample-evaluation and every Jacobian sample-evaluation is counted.
"""

import math
import time

import numpy as np
from scipy.optimize import least_squares
from scipy.special import expit

from .subproblems import NormSubproblem


def softplus(u):
    return np.logaddexp(0.0, u)


class GMM:
    """Population model with a fixed evaluation sample for f(theta)."""

    def __init__(self, n=10, q=20, nu=1.5, noise=1.0, endog=0.5, seed=0, n_eval=200_000):
        rng = np.random.default_rng(seed)
        self.n, self.q, self.nu, self.noise, self.endog = n, q, nu, noise, endog
        self.theta_star = 2.0 * rng.standard_normal(n) / np.sqrt(n)
        self.Pi = rng.standard_normal((n, q)) / np.sqrt(q)
        self.vscale = 0.5
        Z, W, _, _ = self._draw(np.random.default_rng(seed + 10_000), n_eval, need_y=False)
        self.eval_Z, self.eval_W = Z, W
        self.eval_hstar = softplus(W @ self.theta_star)

    def _draw(self, rng, b, need_y=True):
        Z = rng.standard_normal((b, self.q))
        V = self.vscale * rng.standard_normal((b, self.n))
        W = Z @ self.Pi.T + V
        if not need_y:
            return Z, W, None, None
        if self.nu is None:
            T = rng.standard_normal(b)
        else:
            T = rng.standard_t(self.nu, size=b)
        e = self.endog * V[:, 0] / self.vscale + self.noise * T
        Y = softplus(W @ self.theta_star) + e
        return Z, W, Y, None

    def sample(self, rng, b):
        Z, W, Y, _ = self._draw(rng, b)
        return Z, W, Y

    def F_true(self, th):
        r = self.eval_hstar - softplus(self.eval_W @ th)
        return self.eval_Z.T @ r / len(r)

    def f_true(self, th):
        return float(np.linalg.norm(self.F_true(th)))


def per_sample_residuals(th, Z, W, Y):
    return Z * (Y - softplus(W @ th))[:, None]


def mean_jacobian(th, Z, W):
    return -(Z * expit(W @ th)[:, None]).T @ W / len(W)


def geometric_median(P, iters=50, tol=1e-12):
    """Weiszfeld iterations for the geometric median of the rows of P."""
    m = np.median(P, axis=0)
    for _ in range(iters):
        d = np.linalg.norm(P - m, axis=1)
        if np.any(d < 1e-15):
            return P[np.argmin(d)]
        w = 1.0 / d
        m_new = (w[:, None] * P).sum(axis=0) / w.sum()
        if np.linalg.norm(m_new - m) <= tol * (1 + np.linalg.norm(m)):
            return m_new
        m = m_new
    return m


class Cost:
    def __init__(self):
        self.F = 0
        self.J = 0

    @property
    def total(self):
        return self.F + self.J


class SampledFunction:
    """Estimators built from one residual batch S (size b_F) and its first b_J samples T.

    robust(x): estimate of F(x) from S (mean or geometric median-of-means); costs b_F.
    small(x):  mean of the residual samples over T; costs b_J. Only increments of `small` are
               used, so its noise cancels to first order.
    jac(x):    mean of the Jacobian samples over T; costs b_J.
    The trial values in the descent test are F_hat(y) + small(z) - small(y): their slope at y
    is exactly jac(y), so the test is consistent with the model, and each trial costs b_J.
    With ref = (x_ref, F_ref, J_ref) (finite populations), the estimators use the control
    variates g_i(x) - g_i(x_ref) + F_ref (loopless variance reduction).
    """

    def __init__(self, Z, W, Y, bJ, cost, estimator="mean", blocks=15, ref=None):
        self.Z, self.W, self.Y = Z, W, Y
        self.bJ = min(bJ, len(Y))
        self.cost = cost
        self.estimator = estimator
        self.blocks = blocks
        self.ref = ref
        self._rc = (None, None)
        self._sc = (None, None)
        if ref is not None:
            x_ref, F_ref, J_ref = ref
            self.Rref = per_sample_residuals(x_ref, Z, W, Y)
            self.cost.F += len(Y)
            self.Jref_T = mean_jacobian(x_ref, Z[:self.bJ], W[:self.bJ])
            self.cost.J += self.bJ
            self.F_ref, self.J_ref = F_ref, J_ref

    def _estimate(self, R):
        if self.estimator == "mean" or len(R) < 2 * self.blocks:
            return R.mean(axis=0)
        K = self.blocks
        b = (len(R) // K) * K
        means = R[:b].reshape(K, b // K, -1).mean(axis=1)
        return geometric_median(means)

    def robust(self, th):
        cx, cF = self._rc
        if cx is not None and np.array_equal(cx, th):
            return cF
        R = per_sample_residuals(th, self.Z, self.W, self.Y)
        self.cost.F += len(R)
        F = self._estimate(R - self.Rref) + self.F_ref if self.ref is not None else self._estimate(R)
        self._rc = (th.copy(), F)
        return F

    def small(self, th):
        cx, cF = self._sc
        if cx is not None and np.array_equal(cx, th):
            return cF
        b = self.bJ
        F = per_sample_residuals(th, self.Z[:b], self.W[:b], self.Y[:b]).mean(axis=0)
        self.cost.F += b
        self._sc = (th.copy(), F)
        return F

    def jac(self, th):
        self.cost.J += self.bJ
        J = mean_jacobian(th, self.Z[:self.bJ], self.W[:self.bJ])
        if self.ref is not None:
            J = J - self.Jref_T + self.J_ref
        return J


class OnlineSampler:
    def __init__(self, model, rng):
        self.model, self.rng = model, rng

    def batch(self, bF):
        return self.model.sample(self.rng, bF)


class FiniteSampler:
    """Finite data set; batches without replacement (simple random sample) or with it."""

    def __init__(self, Z, W, Y, rng, replace=False):
        self.Z, self.W, self.Y = Z, W, Y
        self.N = len(Y)
        self.rng, self.replace = rng, replace

    def batch(self, bF):
        if not self.replace and bF >= self.N:
            return self.Z, self.W, self.Y
        idx = self.rng.choice(self.N, size=bF, replace=self.replace)
        return self.Z[idx], self.W[idx], self.Y[idx]

    def full(self, th, cost):
        cost.F += self.N
        cost.J += self.N
        R = per_sample_residuals(th, self.Z, self.W, self.Y)
        return R.mean(axis=0), mean_jacobian(th, self.Z, self.W)


def _norm_step(sub, mode, H):
    if mode == "ts":
        d, lin, _ = sub.three_squares(H)
        tau = sub.fnorm
        return d, (tau / 2 + lin * lin / (2 * tau)) if tau > 0 else 0.0
    return sub.norm_step(H)


def sagn(sampler, x0, f_eval, budget, b0=64, growth=2.0, ratio=1.0, cap=None,
         estimator="mean", blocks=15, accel=True, mode="norm", H0=1.0, name="S-AGN-R",
         vr=None, record_every=1, time_limit=120.0, shrink=10.0):
    """Stochastic AGN-R (Algorithm 2 on sampled functions) and its ablations.

    Iteration t draws a residual batch of size b_t = min(cap, ceil(b0 growth^t)) and uses its
    first min(cap, ceil(b0 growth^t / ratio)) samples for the Jacobian and for all increments. The residual is
    estimated robustly (mean or median-of-means over the whole batch) only at x_{t-1}; the
    values at y_t and at the trial points are this estimate plus small-batch increments.
    Increments g(y; xi) - g(x; xi) do not contain the additive noise, so they stay
    light-tailed when the residual samples are heavy-tailed.
    With vr = (p, b), the batch size is fixed to b and a loopless control variate with
    reference refresh probability p is used (finite samplers only).
    """
    cost = Cost()
    x = x0.copy()
    v = x.copy()
    H = None
    M = 0.0
    k = 0
    t0 = time.perf_counter()
    trace = dict(method=name, cost=[0], costF=[0], costJ=[0], time=[0.0], f=[f_eval(x)])
    it = 0
    ref = None
    rng_vr = np.random.default_rng(12345)
    while cost.total < budget and time.perf_counter() - t0 < time_limit:
        it += 1
        if vr is None:
            bF = math.ceil(b0 * growth**it)
            # The Jacobian batch lags the residual batch by the factor `ratio` and keeps
            # growing after the residual batch has reached the cap (finite populations).
            bJ = max(1, math.ceil(b0 * growth**it / ratio))
            if cap is not None:
                bF, bJ = min(bF, cap), min(bJ, cap)
        else:
            bF = vr[1]
            bJ = max(1, math.ceil(bF / ratio))
            if ref is None or rng_vr.random() < vr[0]:
                Fr, Jr = sampler.full(x, cost)
                ref = (x.copy(), Fr, Jr)
        S = SampledFunction(*sampler.batch(bF), bJ, cost, estimator, blocks, ref)
        k += 1
        a = 2.0 / (k + 1)
        Fx = S.robust(x)                      # the only robust (large-batch) estimate
        Tx = S.small(x)
        y, Fy, Ty = x, Fx, Tx
        if accel and k > 1:
            y = (1 - a) * x + a * v
            Ty = S.small(y)
            Fy = Fx + Ty - Tx                 # value at y through a small-batch increment
            if float(np.linalg.norm(Fy)) > float(np.linalg.norm(Fx)):
                k, a, M, v = 1, 1.0, 0.0, x.copy()
                y, Fy, Ty = x, Fx, Tx
        sub = NormSubproblem(Fy, S.jac(y))
        Hs = H0 if H is None else H / shrink
        while True:
            d, model = _norm_step(sub, mode, Hs)
            z = y + d
            fz = float(np.linalg.norm(Fy + S.small(z) - Ty))
            if fz <= model + Hs / 2 * float(d @ d) + 1e-13 * max(1.0, model) or Hs > 1e30:
                break
            Hs *= 2
        H = Hs
        if accel:
            M = max(M, H)
            dv = d if M == H else _norm_step(sub, mode, M)[0]
            v = v + dv / a
        x = z
        if it % record_every == 0:
            trace["cost"].append(cost.total)
            trace["costF"].append(cost.F)
            trace["costJ"].append(cost.J)
            trace["time"].append(time.perf_counter() - t0)
            trace["f"].append(f_eval(x))
    trace["x"] = x
    return trace


def adam(sampler, x0, f_eval, budget, b=128, lr=1e-2, betas=(0.9, 0.999), name="Adam",
         record_every=10, time_limit=120.0):
    """Adam on 0.5 ||F||^2 with the unbiased gradient estimate J_B1' F_B2 (two batches)."""
    cost = Cost()
    x = x0.copy()
    m1 = np.zeros_like(x)
    m2 = np.zeros_like(x)
    t0 = time.perf_counter()
    trace = dict(method=name, cost=[0], costF=[0], costJ=[0], time=[0.0], f=[f_eval(x)])
    it = 0
    while cost.total < budget and time.perf_counter() - t0 < time_limit:
        it += 1
        Z1, W1, _ = sampler.batch(b)
        Z2, W2, Y2 = sampler.batch(b)
        J = mean_jacobian(x, Z1, W1)
        F = per_sample_residuals(x, Z2, W2, Y2).mean(axis=0)
        cost.J += b
        cost.F += b
        g = J.T @ F
        m1 = betas[0] * m1 + (1 - betas[0]) * g
        m2 = betas[1] * m2 + (1 - betas[1]) * g * g
        mh = m1 / (1 - betas[0]**it)
        vh = m2 / (1 - betas[1]**it)
        x = x - lr * mh / (np.sqrt(vh) + 1e-8)
        if it % record_every == 0:
            trace["cost"].append(cost.total)
            trace["costF"].append(cost.F)
            trace["costJ"].append(cost.J)
            trace["time"].append(time.perf_counter() - t0)
            trace["f"].append(f_eval(x))
    trace["x"] = x
    return trace


def saa_lm(sampler, x0, f_eval, N, name="SAA+LM"):
    """Sample average approximation: one batch of N samples, then MINPACK LM to convergence.

    Every residual evaluation costs N sample-evaluations, every Jacobian evaluation N.
    """
    cost = Cost()
    t0 = time.perf_counter()
    Z, W, Y = sampler.batch(N)

    def fun(th):
        cost.F += N
        return per_sample_residuals(th, Z, W, Y).mean(axis=0)

    def jac(th):
        cost.J += N
        return mean_jacobian(th, Z, W)

    res = least_squares(fun, x0.copy(), jac=jac, method="lm", xtol=1e-12, ftol=1e-12,
                        gtol=1e-12)
    return dict(method=name, N=N, cost=cost.total, costF=cost.F, costJ=cost.J,
                time=time.perf_counter() - t0, f=f_eval(res.x), x=res.x)
