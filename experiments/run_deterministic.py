"""Deterministic benchmark: NIST StRD, UCI data and model problems.

Writes results/deterministic.json (full traces) and results/deterministic_summary.csv
(linearizations, residual evaluations and seconds to reach the relative targets).
Run:  python run_deterministic.py [--quick]
"""

import sys

from agnlib.common import single_thread

single_thread()

import csv  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

from agnlib import methods as M  # noqa: E402
from agnlib import problems as P  # noqa: E402
from agnlib.common import RESULTS, save_traces  # noqa: E402

TARGETS = (1e-4, 1e-8)
SHRINK = 10.0  # backtracking restarts from H_{k-1}/SHRINK (all Gauss--Newton-type methods)
MAX_LIN = 5000
TIME_LIMIT = 60.0


def suite(quick=False):
    nist = ["Misra1a", "MGH09", "Thurber", "Eckerle4", "Rat43", "BoxBOD", "Bennett5", "MGH10",
            "Lanczos1"]
    probs = [P.nist(n, s) for n in nist for s in (1, 2)]
    probs += [P.ncr(6), P.ncr(8), P.soft_bellman(), P.softplus_regression(m=1000, n=100),
              P.wdbc_logistic_vector(1e-2), P.wdbc_logistic_vector(1e-4),
              P.wdbc_logistic(1e-3), P.wdbc_logistic(1e-4),
              P.synthetic_l1_logistic()]
    return probs[:4] if quick else probs


def methods_for(p):
    norm = p.kind == "norm"
    ms = [("GN", lambda q, **kw: M.gn(q, shrink=SHRINK, **kw))]
    if norm:
        ms.append(("TS", lambda q, **kw: M.gn(q, mode="ts", shrink=SHRINK, **kw)))
    if np.isfinite(p.L):
        ms.append(("APL-8", lambda q, **kw: M.dp_fixed(q, **kw)))
    ms.append(("APL-12", lambda q, **kw: M.dp_bt(q, **kw)))
    if norm:
        ms.append(("LM", lambda q, max_lin, time_limit, tol: M.lm(q, max_lin=max_lin,
                                                                 time_limit=time_limit)))
    ms.append(("AGN", lambda q, **kw: M.agn(q, guard="lazy", shrink=SHRINK, **kw)))
    ms.append(("AGN-R", lambda q, **kw: M.agn(q, guard="probe", shrink=SHRINK, **kw)))
    if norm:
        ms.append(("ATS-R", lambda q, **kw: M.agn(q, mode="ts", guard="probe", shrink=SHRINK,
                                                   **kw)))
    return ms


def main():
    quick = "--quick" in sys.argv
    all_traces, rows = [], []
    for p in suite(quick):
        f0 = p.f(p.x0)
        tol = 1e-12 * max(f0 - p.f_ref, 1e-300)
        trs = []
        for name, run in methods_for(p):
            best = None
            for rep in range(3):  # repeat for stable timing; the iterates are deterministic
                tr = run(p, max_lin=MAX_LIN, time_limit=TIME_LIMIT, tol=tol)
                tr.method = name
                if best is None or tr.time[-1] < best.time[-1]:
                    best = tr
                if tr.time[-1] > 5.0:  # long runs: one repetition is enough
                    break
            trs.append(best)
        f_star = min([p.f_ref] + [min(t.f) for t in trs])
        all_traces.append((p.name, f_star, f0, trs))
        line = [p.name[:44].ljust(44)]
        for t in trs:
            hit = M.first_hit(t, f_star + TARGETS[-1] * (f0 - f_star))
            line.append(f"{t.method}:{hit[0] if hit else '-'}")
            for eps in TARGETS:
                h = M.first_hit(t, f_star + eps * (f0 - f_star))
                rows.append(dict(problem=p.name, method=t.method, target=eps,
                                 lin=h[0] if h else "", res=h[1] if h else "",
                                 seconds=f"{h[2]:.6f}" if h else "",
                                 final_gap=f"{t.f[-1] - f_star:.3e}",
                                 f_star=f"{f_star:.15g}", f_ref=f"{p.f_ref:.15g}"))
        print(" ".join(line), flush=True)
    RESULTS.mkdir(exist_ok=True)
    save_traces(RESULTS / ("deterministic_quick.json" if quick else "deterministic.json"),
                all_traces, extra=dict(targets=TARGETS, max_lin=MAX_LIN, time_limit=TIME_LIMIT))
    with open(RESULTS / ("deterministic_quick.csv" if quick else "deterministic_summary.csv"),
              "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"total {time.time() - t0:.1f}s")
