"""Stochastic experiments on nonlinear instrumental-variable GMM.

Part A/B: online iid batches from the population, Gaussian (A) and Student-t (nu = 1.5,
          infinite variance) noise (B). 20 seeds; medians and 90% quantiles of f(x) / f(x0).
Part C:   a finite data set (N = 20000, over-identified, f* > 0): batches without and with
          replacement, a loopless control-variate estimator, and the full-batch method.

Writes results/stochastic_online.json and results/stochastic_finite.json.
Run:  python run_stochastic.py [--quick] [--finite-only]
"""

from agnlib.common import single_thread

single_thread()

import json  # noqa: E402
import sys  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

from agnlib import stochastic as S  # noqa: E402
from agnlib.common import RESULTS, environment  # noqa: E402

QUICK = "--quick" in sys.argv
SEEDS = 4 if QUICK else 20
BUDGET = 2e6 if QUICK else 1e7


def strip(tr):
    tr = dict(tr)
    tr.pop("x", None)
    return tr


def online(nu, tag):
    model = S.GMM(nu=nu, seed=0)
    x0 = np.zeros(model.n)
    f0 = model.f_true(x0)
    configs = [
        ("S-AGN-R, b_J = b_F/16, MoM", dict(ratio=16, estimator="mom")),
        ("S-AGN-R, b_J = b_F/16, mean", dict(ratio=16, estimator="mean")),
        ("S-AGN-R, b_J = b_F, MoM", dict(ratio=1, estimator="mom")),
        ("S-GN, b_J = b_F/16, MoM", dict(ratio=16, estimator="mom", accel=False)),
    ]
    out = dict(nu=nu, f0=f0, runs=[], saa=[], adam=[])
    for name, kw in configs:
        for seed in range(SEEDS):
            tr = S.sagn(S.OnlineSampler(model, np.random.default_rng(seed)), x0, model.f_true,
                        BUDGET, name=name, **kw)
            out["runs"].append(dict(seed=seed, **strip(tr)))
        print(tag, name, "done", flush=True)
    # Adam: learning rates tuned on a grid; all are stored, the best is reported in hindsight
    for lr in (3e-4, 1e-3, 3e-3, 1e-2):
        for seed in range(min(SEEDS, 10)):
            tr = S.adam(S.OnlineSampler(model, np.random.default_rng(seed)), x0, model.f_true,
                        BUDGET, lr=lr, b=256, record_every=100, name=f"Adam (lr={lr:g})",
                        time_limit=600.0)
            out["adam"].append(dict(seed=seed, lr=lr, **strip(tr)))
        print(tag, "Adam", lr, "done", flush=True)
    for N in (10**3, 3 * 10**3, 10**4, 3 * 10**4, 10**5, 3 * 10**5, 10**6):
        for seed in range(min(SEEDS, 10)):
            r = S.saa_lm(S.OnlineSampler(model, np.random.default_rng(seed)), x0, model.f_true, N)
            r.pop("x")
            out["saa"].append(dict(seed=seed, **r))
    print(tag, "SAA done", flush=True)
    return out


def finite():
    model = S.GMM(nu=None, seed=1)
    rng = np.random.default_rng(7)
    N = 20000
    Z, W, Y = model.sample(rng, N)

    def F_full(th):
        return S.per_sample_residuals(th, Z, W, Y).mean(axis=0)

    def f_full(th):
        return float(np.linalg.norm(F_full(th)))

    x0 = np.zeros(model.n)
    ref = least_squares(F_full, x0, jac=lambda th: S.mean_jacobian(th, Z, W), method="lm",
                        xtol=1e-15, ftol=1e-15, gtol=1e-15)
    f_star = float(np.linalg.norm(ref.fun))
    out = dict(N=N, f0=f_full(x0), f_star=f_star, runs=[])
    budget = 3e5 * (1 if QUICK else 10)
    configs = [
        ("Full batch AGN-R", dict(b0=N, growth=1.0, ratio=1)),
        ("S-AGN-R, without replacement", dict(ratio=16, cap=N, replace=False)),
        ("S-AGN-R, with replacement", dict(ratio=16, cap=N, replace=True)),
        ("S-AGN-R, loopless VR", dict(ratio=4, vr=(0.05, 1000), replace=False)),
    ]
    for name, kw in configs:
        kw = dict(kw)
        replace = kw.pop("replace", False)
        b0 = kw.pop("b0", 64)
        for seed in range(10 if not QUICK else 3):
            sampler = S.FiniteSampler(Z, W, Y, np.random.default_rng(seed), replace=replace)
            tr = S.sagn(sampler, x0, f_full, budget, name=name, b0=b0, **kw)
            out["runs"].append(dict(seed=seed, **strip(tr)))
        print("finite", name, "done", flush=True)
    for lr in (1e-3, 3e-3, 1e-2):
        for seed in range(3):
            sampler = S.FiniteSampler(Z, W, Y, np.random.default_rng(seed), replace=False)
            tr = S.adam(sampler, x0, f_full, budget, lr=lr, b=256, record_every=20,
                        name=f"Adam (lr={lr:g})", time_limit=600.0)
            out["runs"].append(dict(seed=seed, **strip(tr)))
    # deterministic reference: MINPACK LM on the full data, every evaluation costs N
    cnt = {"c": 0}
    hist = []

    def fun(th):
        cnt["c"] += N
        r = F_full(th)
        hist.append((cnt["c"], float(np.linalg.norm(r))))
        return r

    def jac(th):
        cnt["c"] += N
        return S.mean_jacobian(th, Z, W)

    least_squares(fun, x0, jac=jac, method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15)
    best, cost, fs = np.inf, [], []
    for c, f in hist:
        best = min(best, f)
        cost.append(c)
        fs.append(best)
    out["runs"].append(dict(seed=0, method="LM (full data)", cost=cost, f=fs))
    print("finite done", flush=True)
    return out


if __name__ == "__main__":
    RESULTS.mkdir(exist_ok=True)
    if "--finite-only" not in sys.argv:
        res = dict(environment=environment(), budget=BUDGET, seeds=SEEDS,
                   gaussian=online(None, "gauss"), student=online(1.5, "student"))
        (RESULTS / f"stochastic_online{'_quick' if QUICK else ''}.json").write_text(
            json.dumps(res))
    fin = dict(environment=environment(), **finite())
    (RESULTS / f"stochastic_finite{'_quick' if QUICK else ''}.json").write_text(json.dumps(fin))
