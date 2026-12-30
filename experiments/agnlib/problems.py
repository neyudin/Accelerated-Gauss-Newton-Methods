"""Test problems: synthetic, NIST StRD, and UCI data.

A problem provides the residual map F, its Jacobian J, the kind of outer function
("norm": phi = ||.||_2 and g = 0; "abs"/"pos": m = 1, phi = |.| or max(., 0), and
g = lam ||.||_1), a starting point, and a reference optimal value f_ref. For problems without
a certified value the reference is computed by an independent solver.
"""

from dataclasses import dataclass, field
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares, minimize
from scipy.special import expit

DATA = Path(__file__).resolve().parents[1] / "data"


@dataclass
class Problem:
    name: str
    kind: str                      # "norm", "abs" or "pos"
    residual: object               # x -> F(x)
    jacobian: object               # x -> J(x)
    x0: np.ndarray
    f_ref: float = np.nan          # reference optimal value of f
    L: float = np.nan              # Lipschitz constant of J if known (for fixed-curvature baselines)
    lam: float = 0.0               # l1 weight for the scalar kinds
    meta: dict = field(default_factory=dict)

    def value_from(self, F, x):
        if self.kind == "norm":
            return float(np.linalg.norm(F))
        u = float(F[0])
        phi = abs(u) if self.kind == "abs" else max(u, 0.0)
        return phi + self.lam * float(np.abs(x).sum())

    def f(self, x):
        return self.value_from(self.residual(x), x)

    def g(self, x):
        return 0.0 if self.kind == "norm" else self.lam * float(np.abs(x).sum())


def _ls_reference(p, x_start, **kw):
    """High-accuracy least-squares reference with MINPACK, polished by a second run."""
    best = None
    for x in [x_start] + kw.pop("extra_starts", []):
        res = least_squares(p.residual, x, jac=p.jacobian, method="lm", xtol=1e-15, ftol=1e-15,
                            gtol=1e-15, max_nfev=200000)
        if best is None or res.cost < best.cost:
            best = res
    return float(np.sqrt(2 * best.cost)), best.x


# ----------------------------------------------------------------------------------------
# Synthetic large-residual regression with softplus link
# ----------------------------------------------------------------------------------------
def softplus_regression(m=2000, n=200, cond=1e3, noise=0.5, seed=0):
    rng = np.random.default_rng(seed)
    U, _ = np.linalg.qr(rng.standard_normal((m, n)))
    V, _ = np.linalg.qr(rng.standard_normal((n, n)))
    sv = np.geomspace(1.0, 1.0 / cond, n) * np.sqrt(m) / 4
    A = (U * sv) @ V.T
    x_true = rng.standard_normal(n) / np.sqrt(n)
    b = np.logaddexp(0.0, A @ x_true) + noise * rng.standard_normal(m)

    def residual(x):
        return np.logaddexp(0.0, A @ x) - b

    def jacobian(x):
        return expit(A @ x)[:, None] * A

    row = np.linalg.norm(A, axis=1).max()
    L = 0.25 * row * np.linalg.norm(A, 2)
    p = Problem(f"Softplus regression (m={m}, n={n}, cond={cond:g})", "norm", residual, jacobian,
                np.zeros(n), L=L, meta=dict(m=m, n=n, cond=cond, noise=noise, seed=seed))
    p.f_ref, p.meta["x_ref"] = _ls_reference(p, np.zeros(n))
    return p


# ----------------------------------------------------------------------------------------
# l1-regularized logistic regression as a convex composite problem with m = 1:
# f(x) = max(F(x), 0) + lam ||x||_1, F(x) = shift + mean(log(1 + exp(-D x))) > 0 is convex
# and max(., 0) is convex and nondecreasing, so the prox-linear model is a minorant (r = 0).
# ----------------------------------------------------------------------------------------
def _wdbc_design():
    data = np.loadtxt(DATA / "wdbc.data", delimiter=",", dtype=str)
    labels = np.where(data[:, 1] == "M", 1.0, -1.0)
    feats = data[:, 2:].astype(float)
    feats = (feats - feats.mean(axis=0)) / feats.std(axis=0)
    return np.column_stack([feats, np.ones(len(feats))]) * labels[:, None]


def wdbc_logistic(lam=1e-3, shift=1.0):
    return l1_logistic(_wdbc_design(), lam, shift, f"UCI WDBC l1-logistic (lam={lam:g})")


def synthetic_l1_logistic(N=2000, n=400, rho=0.95, lam=1e-3, shift=1.0, seed=0):
    """Logistic regression on AR(1)-correlated Gaussian features (ill-conditioned)."""
    rng = np.random.default_rng(seed)
    Z = rng.standard_normal((N, n))
    X = np.empty_like(Z)
    X[:, 0] = Z[:, 0]
    for i in range(1, n):
        X[:, i] = rho * X[:, i - 1] + np.sqrt(1 - rho**2) * Z[:, i]
    w = np.zeros(n)
    w[rng.choice(n, 20, replace=False)] = rng.standard_normal(20)
    labels = np.where(rng.random(N) < expit(X @ w), 1.0, -1.0)
    D = X * labels[:, None]
    return l1_logistic(D, lam, shift, f"Synthetic l1-logistic (N={N}, n={n}, rho={rho:g})")


def l1_logistic(D, lam, shift, name):
    N = len(D)

    def residual(x):
        return np.array([shift + np.mean(np.logaddexp(0.0, -D @ x))])

    def jacobian(x):
        return (-(expit(-D @ x) @ D) / N)[None, :]

    n = D.shape[1]
    # Independent reference: L-BFGS-B on the split form x = u - w, u, w >= 0.
    def split(z):
        u, w = z[:n], z[n:]
        x = u - w
        val = residual(x)[0] + lam * (u.sum() + w.sum())
        gx = jacobian(x)[0]
        return val, np.concatenate([gx + lam, -gx + lam])

    best = None
    for s in range(3):
        z0 = np.abs(np.random.default_rng(s).standard_normal(2 * n)) * (s > 0)
        res = minimize(split, z0, jac=True, method="L-BFGS-B", bounds=[(0, None)] * (2 * n),
                       options=dict(maxiter=100000, maxfun=200000, ftol=1e-16, gtol=1e-12,
                                    maxcor=50))
        if best is None or res.fun < best.fun:
            best = res
    L = 0.25 * np.linalg.norm(D, 2) ** 2 / N  # Lipschitz constant of the gradient of F
    p = Problem(name, "pos", residual, jacobian, np.zeros(n),
                f_ref=float(best.fun), L=L, lam=lam, meta=dict(N=N, n=n, shift=shift))
    p.meta["x_ref"] = best.x[:n] - best.x[n:]
    return p


# ----------------------------------------------------------------------------------------
# NIST StRD nonlinear regression problems (certified values)
# ----------------------------------------------------------------------------------------
NIST_MODELS = {
    "Misra1a": (lambda b, x: b[0] * (1 - np.exp(-b[1] * x)),
                lambda b, x: np.column_stack([1 - np.exp(-b[1] * x), b[0] * x * np.exp(-b[1] * x)])),
    "BoxBOD": (lambda b, x: b[0] * (1 - np.exp(-b[1] * x)),
               lambda b, x: np.column_stack([1 - np.exp(-b[1] * x), b[0] * x * np.exp(-b[1] * x)])),
    "MGH09": (lambda b, x: b[0] * (x**2 + x * b[1]) / (x**2 + x * b[2] + b[3]),
              lambda b, x: np.column_stack([
                  (x**2 + x * b[1]) / (x**2 + x * b[2] + b[3]),
                  b[0] * x / (x**2 + x * b[2] + b[3]),
                  -b[0] * (x**2 + x * b[1]) * x / (x**2 + x * b[2] + b[3])**2,
                  -b[0] * (x**2 + x * b[1]) / (x**2 + x * b[2] + b[3])**2])),
    "Thurber": (lambda b, x: (b[0] + b[1] * x + b[2] * x**2 + b[3] * x**3)
                / (1 + b[4] * x + b[5] * x**2 + b[6] * x**3),
                lambda b, x: _thurber_jac(b, x)),
    "Eckerle4": (lambda b, x: (b[0] / b[1]) * np.exp(-0.5 * ((x - b[2]) / b[1])**2),
                 lambda b, x: _eckerle_jac(b, x)),
    "Rat43": (lambda b, x: b[0] / (1 + np.exp(b[1] - b[2] * x))**(1 / b[3]),
              lambda b, x: _rat43_jac(b, x)),
    "Bennett5": (lambda b, x: b[0] * (b[1] + x)**(-1 / b[2]),
                 lambda b, x: np.column_stack([
                     (b[1] + x)**(-1 / b[2]),
                     -b[0] / b[2] * (b[1] + x)**(-1 / b[2] - 1),
                     b[0] * (b[1] + x)**(-1 / b[2]) * np.log(b[1] + x) / b[2]**2])),
    "Lanczos1": (lambda b, x: b[0] * np.exp(-b[1] * x) + b[2] * np.exp(-b[3] * x)
                 + b[4] * np.exp(-b[5] * x),
                 lambda b, x: np.column_stack([
                     np.exp(-b[1] * x), -b[0] * x * np.exp(-b[1] * x),
                     np.exp(-b[3] * x), -b[2] * x * np.exp(-b[3] * x),
                     np.exp(-b[5] * x), -b[4] * x * np.exp(-b[5] * x)])),
    "MGH10": (lambda b, x: b[0] * np.exp(b[1] / (x + b[2])),
              lambda b, x: np.column_stack([
                  np.exp(b[1] / (x + b[2])),
                  b[0] * np.exp(b[1] / (x + b[2])) / (x + b[2]),
                  -b[0] * b[1] * np.exp(b[1] / (x + b[2])) / (x + b[2])**2])),
}


def _thurber_jac(b, x):
    num = b[0] + b[1] * x + b[2] * x**2 + b[3] * x**3
    den = 1 + b[4] * x + b[5] * x**2 + b[6] * x**3
    return np.column_stack([1 / den, x / den, x**2 / den, x**3 / den,
                            -num * x / den**2, -num * x**2 / den**2, -num * x**3 / den**2])


def _eckerle_jac(b, x):
    e = np.exp(-0.5 * ((x - b[2]) / b[1])**2)
    f = (b[0] / b[1]) * e
    return np.column_stack([e / b[1], -f / b[1] + f * (x - b[2])**2 / b[1]**3,
                            f * (x - b[2]) / b[1]**2])


def _rat43_jac(b, x):
    E = np.exp(b[1] - b[2] * x)
    base = 1 + E
    f = b[0] * base**(-1 / b[3])
    return np.column_stack([base**(-1 / b[3]), -f / b[3] * E / base, f / b[3] * E * x / base,
                            f * np.log(base) / b[3]**2])


def _read_nist(name):
    lines = (DATA / f"{name}.dat").read_text().splitlines()
    starts, cert = [], None
    params = []
    for ln in lines:
        t = ln.split()
        if len(t) >= 5 and t[0].startswith("b") and t[1] == "=":
            params.append((float(t[2]), float(t[3]), float(t[4])))
        if ln.strip().startswith("Residual Sum of Squares:"):
            cert = float(ln.split(":")[1])
    data_start = next(i for i, ln in enumerate(lines) if ln.split()[:3] == ["Data:", "y", "x"])
    xy = np.array([[float(v) for v in ln.split()] for ln in lines[data_start + 1:] if ln.strip()])
    y, x = xy[:, 0], xy[:, 1]
    p = np.array(params)
    return x, y, p[:, 0], p[:, 1], p[:, 2], cert


def nist(name, start=1):
    x, y, s1, s2, bcert, rss = _read_nist(name)
    model, jac = NIST_MODELS[name]
    x0 = s1 if start == 1 else s2

    def residual(b):
        return model(b, x) - y

    def jacobian(b):
        return jac(b, x)

    return Problem(f"NIST {name} (start {start})", "norm", residual, jacobian, x0.copy(),
                   f_ref=float(np.sqrt(rss)), meta=dict(b_cert=bcert, m=len(y), n=len(x0)))


# ----------------------------------------------------------------------------------------
# Nesterov--Chebyshev--Rosenbrock system (nonconvex, hard for all Gauss--Newton methods)
# ----------------------------------------------------------------------------------------
def ncr(n=6):
    def residual(x):
        return np.concatenate([[0.5 * (x[0] - 1)], x[1:] - 2 * x[:-1]**2 + 1])

    def jacobian(x):
        J = np.zeros((n, n))
        J[0, 0] = 0.5
        idx = np.arange(1, n)
        J[idx, idx] = 1.0
        J[idx, idx - 1] = -4 * x[:-1]
        return J

    x0 = np.ones(n)
    x0[0] = -1.0
    return Problem(f"Nesterov-Chebyshev-Rosenbrock (n={n})", "norm", residual, jacobian, x0,
                   f_ref=0.0, L=4.0, meta=dict(n=n))


# ----------------------------------------------------------------------------------------
# Soft Bellman residual of an entropy-regularized MDP (consistent nondegenerate system)
# ----------------------------------------------------------------------------------------
def soft_bellman(states=60, actions=4, gamma=0.95, temp=0.05, seed=0):
    rng = np.random.default_rng(seed)
    P = rng.random((states, actions, states)) ** 4
    P /= P.sum(axis=2, keepdims=True)
    R = rng.standard_normal((states, actions))

    def q(V):
        return R + gamma * P @ V

    def residual(V):
        Q = q(V)
        mx = Q.max(axis=1)
        return V - (mx + temp * np.log(np.exp((Q - mx[:, None]) / temp).sum(axis=1)))

    def jacobian(V):
        Q = q(V)
        pi = np.exp((Q - Q.max(axis=1, keepdims=True)) / temp)
        pi /= pi.sum(axis=1, keepdims=True)
        return np.eye(states) - gamma * np.einsum("sa,sat->st", pi, P)

    L = gamma**2 / temp * np.sqrt(states)  # coarse bound, not used by adaptive methods
    return Problem(f"Soft Bellman residual (|S|={states}, gamma={gamma})", "norm", residual,
                   jacobian, np.zeros(states), f_ref=0.0, L=L,
                   meta=dict(states=states, actions=actions, gamma=gamma, temp=temp))


# ----------------------------------------------------------------------------------------
# UCI WDBC: vector of per-sample logistic losses plus ridge components (convex, f* > 0)
# ----------------------------------------------------------------------------------------
def wdbc_logistic_vector(mu=1e-2):
    D = _wdbc_design()
    N, n = D.shape
    sq = np.sqrt(mu)

    def residual(x):
        return np.concatenate([np.logaddexp(0.0, -D @ x), sq * x])

    def jacobian(x):
        return np.vstack([-expit(-D @ x)[:, None] * D, sq * np.eye(n)])

    L = 0.25 * np.linalg.norm(D, axis=1).max() * np.linalg.norm(D, 2)
    p = Problem(f"UCI WDBC logistic residuals (mu={mu:g})", "norm", residual,
                jacobian, np.zeros(n), L=L, meta=dict(N=N, n=n, mu=mu))
    p.f_ref, p.meta["x_ref"] = _ls_reference(p, np.zeros(n))
    return p


# ----------------------------------------------------------------------------------------
# Tall softplus regression for the sketching experiments (m >> n)
# ----------------------------------------------------------------------------------------
def tall_softplus(m=40000, n=400, cond=100.0, noise=0.0, seed=0, reference=True):
    """F(x) = softplus(A x) - b with b = softplus(A x_true) + noise * N(0, I).

    noise = 0 gives a consistent system (f* = 0); noise > 0 gives f* > 0, and the reference
    value is computed by MINPACK LM.
    """
    rng = np.random.default_rng(seed)
    U, _ = np.linalg.qr(rng.standard_normal((m, n)))
    V, _ = np.linalg.qr(rng.standard_normal((n, n)))
    sv = np.geomspace(1.0, 1.0 / cond, n) * np.sqrt(m) / 4
    A = (U * sv) @ V.T
    x_true = rng.standard_normal(n) / np.sqrt(n)
    b = np.logaddexp(0.0, A @ x_true) + noise * rng.standard_normal(m)

    def residual(x):
        return np.logaddexp(0.0, A @ x) - b

    def jacobian(x):
        return expit(A @ x)[:, None] * A

    p = Problem(f"Tall softplus (m={m}, n={n}, noise={noise:g})", "norm", residual, jacobian,
                np.zeros(n), f_ref=0.0 if noise == 0 else np.nan,
                meta=dict(m=m, n=n, cond=cond, noise=noise, seed=seed))
    if noise > 0 and reference:
        p.f_ref, p.meta["x_ref"] = _ls_reference(p, np.zeros(n))
    return p
