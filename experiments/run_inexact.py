"""Inexact oracles.

Part A: Lotka--Volterra fit to the Hudson Bay data; residuals and Jacobians are computed by
        numerical integration with separate tolerances (tol_F, tol_J).
Part B: injected absolute errors (systematic and random) on a sharp consistent system
        (f* = 0, soft Bellman residual): accuracy floor versus residual and Jacobian errors.
Part C: injected relative (Polyak-type) and mixed errors on the same system.

Writes results/inexact_*.json and results/inexact_*.csv.
"""

from agnlib.common import single_thread

single_thread()

import csv  # noqa: E402
import json  # noqa: E402

import numpy as np  # noqa: E402

from agnlib import methods as M  # noqa: E402
from agnlib import ode  # noqa: E402
from agnlib import problems as P  # noqa: E402
from agnlib.common import RESULTS, environment  # noqa: E402
from agnlib.inexact import InjectedOracle  # noqa: E402

SHRINK = 10.0
STARTS = {"A": [0.5, 0.02, 1.0, 0.03, 30.0, 4.0], "B": [1.0, 0.05, 0.5, 0.01, 20.0, 10.0],
          "D": [0.8, 0.04, 1.2, 0.04, 30.0, 4.0], "E": [0.4, 0.03, 0.6, 0.02, 60.0, 2.0]}
TOLS = [(1e-10, 1e-10), (1e-10, 1e-6), (1e-10, 1e-4), (1e-10, 1e-2), (1e-6, 1e-6),
        (1e-4, 1e-4), (1e-2, 1e-2)]


def true_gaps(p, tr, f_star):
    return [float(p.f(x) - f_star) for x in tr.info.pop("xs")]


def part_a():
    p = ode.lotka_volterra_problem()
    lv = p.meta["lv"]
    f_star = p.f_ref
    rows, runs = [], []
    for key, start in STARTS.items():
        p.x0 = np.log(np.array(start, dtype=float))
        f0 = p.f(p.x0)
        for tolF, tolJ in TOLS:
            for name, kw in [("GN", dict(fn=M.gn)), ("AGN-R", dict(fn=M.agn, guard="probe")),
                             ("ATS-R", dict(fn=M.agn, guard="probe", mode="ts"))]:
                best = None
                for _ in range(3):
                    fn = kw["fn"]
                    extra = {k: v for k, v in kw.items() if k != "fn"}
                    o = ode.ToleranceOracle(p, tolF, tolJ)
                    n0, s0 = lv.nfev, lv.nfev_sens
                    tr = fn(p, oracle=o, shrink=SHRINK, max_lin=60, tol=-1.0, keep_x=True,
                            **extra)
                    tr.info["nfev"] = lv.nfev - n0
                    tr.info["nfev_sens"] = lv.nfev_sens - s0
                    if best is None or tr.time[-1] < best.time[-1]:
                        best = tr
                tr = best
                gaps = true_gaps(p, tr, f_star)
                for eps in (1e-4, 1e-8):
                    hit = next(((l, t) for l, t, g in zip(tr.lin, tr.time, gaps)
                                if g <= eps * (f0 - f_star)), None)
                    rows.append(dict(start=key, tolF=tolF, tolJ=tolJ, method=name, target=eps,
                                     lin=hit[0] if hit else "",
                                     seconds=f"{hit[1]:.5f}" if hit else "",
                                     final_rel_gap=f"{gaps[-1] / (f0 - f_star):.3e}"))
                runs.append(dict(start=key, tolF=tolF, tolJ=tolJ, method=name, lin=tr.lin,
                                 time=tr.time, gap=gaps, f0=f0,
                                 nfev=tr.info["nfev"], nfev_sens=tr.info["nfev_sens"]))
        # reference: MINPACK LM with tight tolerances
        tr = M.lm(p, max_lin=60)
        runs.append(dict(start=key, tolF=1e-12, tolJ=1e-12, method="LM", lin=tr.lin,
                         time=tr.time, gap=[f - f_star for f in tr.f], f0=f0))
        hit = next(((l, t) for l, t, f in zip(tr.lin, tr.time, tr.f)
                    if f - f_star <= 1e-8 * (f0 - f_star)), None)
        rows.append(dict(start=key, tolF=1e-12, tolJ=1e-12, method="LM", target=1e-8,
                         lin=hit[0] if hit else "", seconds=f"{hit[1]:.5f}" if hit else "",
                         final_rel_gap=f"{(tr.f[-1] - f_star) / (f0 - f_star):.3e}"))
        print("LV start", key, "done", flush=True)
    save("inexact_lv", rows, runs, dict(f_star=f_star, x_star=np.exp(p.meta["x_ref"]).tolist()))


def part_b():
    """Sharp consistent system (f* = 0): value errors set an accuracy floor proportional to
    the error, slope errors only slow the method down."""
    p = P.soft_bellman()
    rows, runs = [], []
    levels = [1e-10, 1e-8, 1e-6, 1e-4, 1e-2]
    levels_J = [1e-4, 1e-3, 1e-2, 2e-2, 4e-2]  # below sigma_min(J) ~ 0.049 at the start
    for systematic in (True, False):
        for which in ("F", "J"):
            for e in (levels if which == "F" else levels_J):
                for seed in range(5):
                    kw = dict(eF=e) if which == "F" else dict(eJ=e)
                    o = InjectedOracle(p, seed=seed, systematic=systematic, **kw)
                    tr = M.agn(p, guard="probe", shrink=SHRINK, oracle=o, max_lin=80, tol=-1.0,
                               keep_x=True)
                    gaps = true_gaps(p, tr, 0.0)
                    err = kw.get("eF", kw.get("eJ"))
                    floor = float(np.median(gaps[-10:]))
                    hit = next((lin for lin, g in zip(tr.lin, gaps) if g <= 1e-10), "")
                    rows.append(dict(kind=which, systematic=systematic, error=err, seed=seed,
                                     floor=f"{floor:.3e}", lin_to_1e10=hit))
                    if seed == 0:
                        runs.append(dict(kind=which, systematic=systematic, error=err,
                                         lin=tr.lin, gap=gaps))
            print("part B", which, systematic, "done", flush=True)
    save("inexact_injected", rows, runs, dict(problem=p.name, sigma_min=float(
        np.linalg.svd(p.jacobian(np.zeros(60)), compute_uv=False).min())))


def part_c():
    """Relative (Polyak-type) and mixed errors on the same system: linear convergence to the
    absolute part of the error, no floor for purely relative errors."""
    p = P.soft_bellman()
    rows, runs = [], []
    for delta in (0.0, 0.05, 0.1, 0.2, 0.3):
        for mix in (0.0, 1e-8, 1e-5):
            for seed in range(5):
                o = InjectedOracle(p, relF=delta, relJ=delta, eF=mix, seed=seed)
                tr = M.agn(p, guard="probe", shrink=SHRINK, oracle=o, max_lin=80, tol=-1.0,
                           keep_x=True)
                gaps = true_gaps(p, tr, 0.0)
                rows.append(dict(delta=delta, eF_abs=mix, seed=seed, final=f"{gaps[-1]:.3e}"))
                if seed == 0:
                    runs.append(dict(delta=delta, eF_abs=mix, lin=tr.lin, gap=gaps))
    print("part C done", flush=True)
    save("inexact_relative", rows, runs, dict(problem=p.name))


def save(stem, rows, runs, extra):
    RESULTS.mkdir(exist_ok=True)
    with open(RESULTS / f"{stem}.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    (RESULTS / f"{stem}.json").write_text(json.dumps(dict(environment=environment(),
                                                          extra=extra, runs=runs)))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
