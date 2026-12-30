"""Sketching for tall problems: dense SVD steps versus randomized linear algebra.

Writes results/sketch.json and results/sketch.csv. Timing is single-threaded.
"""

from agnlib.common import single_thread

single_thread()

import csv  # noqa: E402
import sys  # noqa: E402

import numpy as np  # noqa: E402

from agnlib import methods as M  # noqa: E402
from agnlib import problems as P  # noqa: E402
from agnlib.common import RESULTS, save_traces  # noqa: E402
from agnlib.sketching import SketchPrecondOracle, SketchSolveOracle  # noqa: E402

SHRINK = 10.0
TIME_LIMIT = 120.0


def run(quick=False):
    m, n = (8000, 200) if quick else (40000, 400)
    s = 4 * n
    rows, traces = [], []
    for noise in (0.0, 0.1):
        p = P.tall_softplus(m=m, n=n, noise=noise)
        f0 = p.f(p.x0)
        tol = 1e-12 * f0
        cfg = [
            ("GN", lambda: M.gn(p, shrink=SHRINK, tol=tol, max_lin=500, time_limit=TIME_LIMIT)),
            ("LM", lambda: M.lm(p, max_lin=500, time_limit=TIME_LIMIT)),
            ("AGN-R", lambda: M.agn(p, guard="probe", shrink=SHRINK, tol=tol, max_lin=500,
                                    time_limit=TIME_LIMIT)),
            ("ATS-R", lambda: M.agn(p, mode="ts", guard="probe", shrink=SHRINK, tol=tol,
                                    max_lin=500, time_limit=TIME_LIMIT)),
            ("AGN-R + CountSketch", lambda: M.agn(
                p, guard="probe", shrink=SHRINK, tol=tol, max_lin=500, time_limit=TIME_LIMIT,
                oracle=SketchSolveOracle(p, "countsketch", s))),
            ("AGN-R + SRDCT", lambda: M.agn(
                p, guard="probe", shrink=SHRINK, tol=tol, max_lin=500, time_limit=TIME_LIMIT,
                oracle=SketchSolveOracle(p, "srdct", s))),
            ("AGN-R + row sampling", lambda: M.agn(
                p, guard="probe", shrink=SHRINK, tol=tol, max_lin=500, time_limit=TIME_LIMIT,
                oracle=SketchSolveOracle(p, "uniform", s))),
            ("ATS-R + sketch-precond.", lambda: M.agn(
                p, mode="ts", guard="probe", shrink=SHRINK, tol=tol, max_lin=500,
                time_limit=TIME_LIMIT, oracle=SketchPrecondOracle(p, s))),
        ]
        trs = []
        for name, fn in cfg:
            tr = fn()
            tr.method = name
            trs.append(tr)
            print(p.name, name, "final", tr.f[-1], "lin", tr.lin[-1], "time", round(tr.time[-1], 2),
                  flush=True)
        f_star = min([p.f_ref] + [min(t.f) for t in trs]) if noise > 0 else 0.0
        traces.append((p.name, f_star, f0, trs))
        for t in trs:
            for eps in (1e-2, 1e-4, 1e-6, 1e-8):
                h = M.first_hit(t, f_star + eps * (f0 - f_star))
                rows.append(dict(problem=p.name, method=t.method, target=eps,
                                 lin=h[0] if h else "", seconds=f"{h[2]:.3f}" if h else "",
                                 final_rel_gap=f"{(t.f[-1] - f_star) / (f0 - f_star):.3e}"))
    stem = "sketch_quick" if quick else "sketch"
    save_traces(RESULTS / f"{stem}.json", traces, extra=dict(m=m, n=n, s=s))
    with open(RESULTS / f"{stem}.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    run(quick="--quick" in sys.argv)
