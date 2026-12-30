"""Stochastic Gauss-Newton with growing residual batches at a nondegenerate root.

Problem.  F(x) = A e + (c/2) (B e)*(B e),  e = x - x_star,  n = m = 20, with a noisy oracle
    F(x, zeta) = F(x) + xi,        xi   i.i.d. coordinates (Gaussian or Student t_{1.5}),
    J(x, zeta) = J(x) + Xi,        Xi   i.i.d. Gaussian entries.
The loss is f(x) = ||F(x)|| and f* = 0.

Methods.
    sgn_geom   plain Gauss-Newton steps, curvature H = 2L, residual batch b_F = 256 * g^j
               (g = 4 for Gaussian and g = 8 for Student noise), constant Jacobian batch 256
    sgn_equal  the same with b_J = b_F
    sgn_fixed  the same with constant batches b_F = b_J
    sgd        mini-batch SGD on (1/2)||F||^2 with the unbiased gradient J_hat^T F_hat
               (independent batches), step eta0 / (1 + k / k0), best (eta0, k0) of a grid

Output: results/root_sampling.json.   Usage: python3 run_root_sampling.py [--quick]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

from gnsteps import norm_step

QUICK = "--quick" in sys.argv
OUT = Path(__file__).resolve().parent / "results"
OUT.mkdir(exist_ok=True)

N = 20
C_QUAD = 0.1           # Lipschitz constant L of the Jacobian
S_F = 1.0              # scale of one residual-noise coordinate
S_J = 0.05             # standard deviation of one Jacobian-noise entry
SEEDS = 5 if QUICK else 20
BUDGET = {"gauss": 2e5 if QUICK else 2e7, "student": 2e5 if QUICK else 2e6}
B_J = 256              # constant Jacobian batch of sgn_geom


def make_problem(seed=0):
    rng = np.random.default_rng(seed)
    U, _ = np.linalg.qr(rng.standard_normal((N, N)))
    V, _ = np.linalg.qr(rng.standard_normal((N, N)))
    sv = np.linspace(0.3, 3.0, N)   # sigma_min(A) = 0.3, sigma_max(A) = 3
    A = U @ np.diag(sv) @ V.T
    B, _ = np.linalg.qr(rng.standard_normal((N, N)))
    xs = rng.standard_normal(N)
    e0 = rng.standard_normal(N)
    x0 = xs + 2.0 * e0 / np.linalg.norm(e0)

    def F(x):
        be = B @ (x - xs)
        return A @ (x - xs) + 0.5 * C_QUAD * be * be

    def J(x):
        be = B @ (x - xs)
        return A + C_QUAD * be[:, None] * B
    return F, J, x0, xs


def block_means(rng, kind, blocks, size):
    """Means of `blocks` independent blocks of `size` noise vectors (chunked generation)."""
    out = np.zeros((blocks, N))
    for b in range(blocks):
        left, acc = size, np.zeros(N)
        while left > 0:
            c = int(min(left, 200_000))
            if kind == "gauss":
                acc += S_F * np.sqrt(c) * rng.standard_normal(N)      # exact law of a Gaussian sum
            else:
                acc += S_F * rng.standard_t(1.5, size=(c, N)).sum(axis=0)
            left -= c
        out[b] = acc / size
    return out


def robust_mean(mu):
    """Median-of-means selection: the block mean with the smallest median distance to the others."""
    if len(mu) == 1:
        return mu[0]
    dist = np.linalg.norm(mu[:, None, :] - mu[None, :, :], axis=2)
    return mu[np.argmin(np.median(dist, axis=1))]


def residual_estimate(rng, Fx, kind, b, blocks):
    blocks = max(1, min(blocks, b))
    size = max(1, b // blocks)
    return Fx + robust_mean(block_means(rng, kind, blocks, size)), blocks * size


def jacobian_estimate(rng, Jx, b):
    return Jx + S_J / np.sqrt(b) * rng.standard_normal(Jx.shape)


def run_sgn(kind, seed, b0, growth, bJ_rule, blocks, budget):
    F, J, x, _ = make_problem()
    rng = np.random.default_rng(1000 + seed)
    H = 2 * C_QUAD
    usedF = usedJ = 0
    tr = dict(nF=[0], nJ=[0], f=[float(np.linalg.norm(F(x)))])
    j = 0
    while True:
        bF = int(round(b0 * growth ** j))
        bJ = bF if bJ_rule == "equal" else int(bJ_rule)
        if usedF + bF > budget:
            break
        Fh, nF = residual_estimate(rng, F(x), kind, bF, blocks)
        Jh = jacobian_estimate(rng, J(x), bJ)
        d, _ = norm_step(Fh, Jh, H)
        x = x + d
        usedF += nF
        usedJ += bJ
        tr["nF"].append(usedF); tr["nJ"].append(usedJ); tr["f"].append(float(np.linalg.norm(F(x))))
        j += 1
        if j > 400:
            break
    return tr


def run_sgd(kind, seed, eta0, k0, batch, budget):
    F, J, x, _ = make_problem()
    rng = np.random.default_rng(2000 + seed)
    iters = int(budget // batch)
    rec = np.unique(np.round(np.logspace(0, np.log10(iters), 60)).astype(int))
    tr = dict(nF=[0], nJ=[0], f=[float(np.linalg.norm(F(x)))])
    ri = 0
    for k in range(1, iters + 1):
        if kind == "gauss":
            noise = S_F / np.sqrt(batch) * rng.standard_normal(N)
        else:
            noise = S_F * rng.standard_t(1.5, size=(batch, N)).mean(axis=0)
        Fh = F(x) + noise
        Jh = J(x) + S_J / np.sqrt(batch) * rng.standard_normal((N, N))
        x = x - eta0 / (1.0 + k / k0) * (Jh.T @ Fh)
        if not np.all(np.isfinite(x)) or np.linalg.norm(x) > 1e6:
            tr["nF"].append(k * batch); tr["nJ"].append(k * batch); tr["f"].append(float("inf"))
            break
        if ri < len(rec) and k == rec[ri]:
            tr["nF"].append(k * batch); tr["nJ"].append(k * batch)
            tr["f"].append(float(np.linalg.norm(F(x))))
            ri += 1
    return tr


def main():
    t0 = time.time()
    res = dict(n=N, L=C_QUAD, s_F=S_F, s_J=S_J, sigma_F=S_F * np.sqrt(N), seeds=SEEDS,
               budget=BUDGET, b_J=B_J, runs={})
    for kind in ("gauss", "student"):
        growth = 4.0 if kind == "gauss" else 8.0
        blocks = 1 if kind == "gauss" else 9
        runs = {}
        budget = BUDGET[kind]
        runs["sgn_geom"] = [run_sgn(kind, s, 256, growth, B_J, blocks, budget) for s in range(SEEDS)]
        runs["sgn_equal"] = [run_sgn(kind, s, 256, growth, "equal", blocks, budget) for s in range(SEEDS)]
        runs["sgn_fixed"] = [run_sgn(kind, s, 1024, 1.0, B_J, blocks, min(budget, 2e5)) for s in range(SEEDS)]
        if kind == "student":
            runs["sgn_geom_mean"] = [run_sgn(kind, s, 256, growth, B_J, 1, budget) for s in range(SEEDS)]
        # SGD baseline: small grid, the best final median is kept
        best = None
        sgd_seeds = 3 if QUICK else 5
        sgd_budget = min(budget, 2e6)
        for eta0 in (0.03, 0.1, 0.2):
            for k0 in (100.0, 1000.0, 10000.0):
                trs = [run_sgd(kind, s, eta0, k0, 20, sgd_budget) for s in range(sgd_seeds)]
                final = float(np.median([t["f"][-1] for t in trs]))
                if best is None or final < best[0]:
                    best = (final, eta0, k0, trs)
        runs["sgd"] = best[3]
        res["runs"][kind] = dict(traces=runs, sgd_eta0=best[1], sgd_k0=best[2], growth=growth,
                                 blocks=blocks)
        print(kind, "done", round(time.time() - t0, 1), "s; best SGD:", best[1], best[2], best[0])
    name = "root_sampling_quick.json" if QUICK else "root_sampling.json"
    with open(OUT / name, "w") as fh:
        json.dump(res, fh)
    # short summary
    for kind in res["runs"]:
        for meth, trs in res["runs"][kind]["traces"].items():
            fin = np.median([t["f"][-1] for t in trs])
            nF = np.median([t["nF"][-1] for t in trs]); nJ = np.median([t["nJ"][-1] for t in trs])
            print(f"{kind:8s} {meth:14s} final median f = {fin:.3e}  nF = {nF:.2e}  nJ = {nJ:.2e}")


if __name__ == "__main__":
    main()
