"""Shared helpers: single-threaded BLAS for reproducible timing, result storage."""

import json
import os
import platform
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
FIGURES = ROOT.parent / "paper" / "figures"


def single_thread():
    """Pin BLAS/LAPACK to one thread. Call before NumPy is imported for full effect."""
    for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ[var] = "1"
    try:
        from threadpoolctl import threadpool_limits
        threadpool_limits(1)
    except ImportError:  # pragma: no cover
        pass


def environment():
    import numpy
    import scipy
    return dict(python=platform.python_version(), numpy=numpy.__version__,
                scipy=scipy.__version__, machine=platform.machine(),
                system=f"{platform.system()} {platform.release()}",
                processor=platform.processor())


def save_traces(path, traces, extra=None):
    """Store traces (lists of method traces per problem) as JSON."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    out = {"environment": environment(), "extra": extra or {}, "runs": []}
    for prob_name, f_star, f0, trs in traces:
        out["runs"].append({
            "problem": prob_name, "f_star": f_star, "f0": f0,
            "traces": [{"method": t.method, "lin": t.lin, "res": t.res, "time": t.time,
                        "f": t.f, "info": {k: v for k, v in t.info.items() if k != "x"}}
                       for t in trs]})
    path.write_text(json.dumps(out))


def load(path):
    return json.loads(Path(path).read_text())
