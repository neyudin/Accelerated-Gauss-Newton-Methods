"""Randomized numerical linear algebra for tall problems (m >> n).

Two uses of a row sketch S (s x m):

* sketch-and-solve: the subproblem is built from (S F, S J), calibrated so that the model
  equals f(y) at the center. Cost per linearization O(nnz(J) + s n^2) instead of O(m n^2).
  The model error is relative to the model value, so the quadratic convergence at a root
  (f* = 0) is kept; for f* > 0 the accuracy floor is proportional to the distortion.
* sketch-and-precondition: the three-squares step (a ridge least-squares problem) is solved
  by LSQR on the full data, preconditioned with the SVD of S J. The step is exact up to the
  LSQR tolerance, and the cost is O(nnz(J) log(1/tol) + s n^2).

Sketches: CountSketch (sparse embedding), subsampled randomized DCT, uniform row sampling.
"""

import numpy as np
import scipy.sparse as sp
from scipy.fft import dct
from scipy.sparse.linalg import LinearOperator, lsqr

from .methods import Oracle
from .subproblems import NormSubproblem


def countsketch(m, s, rng):
    rows = rng.integers(0, s, size=m)
    signs = rng.choice([-1.0, 1.0], size=m)
    return sp.csr_matrix((signs, (rows, np.arange(m))), shape=(s, m))


def apply_sketch(kind, s, rng, *mats):
    """Apply one random sketch of the given kind to all matrices (stacked by columns)."""
    m = mats[0].shape[0]
    X = np.column_stack([np.asarray(a).reshape(m, -1) for a in mats])
    if kind == "countsketch":
        Y = countsketch(m, s, rng) @ X
    elif kind == "srdct":
        signs = rng.choice([-1.0, 1.0], size=m)
        T = dct(signs[:, None] * X, axis=0, norm="ortho")
        Y = np.sqrt(m / s) * T[rng.choice(m, size=s, replace=False)]
    elif kind == "uniform":
        Y = np.sqrt(m / s) * X[rng.choice(m, size=s, replace=False)]
    else:
        raise ValueError(kind)
    out, c = [], 0
    for a in mats:
        k = 1 if np.ndim(a) == 1 else a.shape[1]
        out.append(Y[:, c:c + k].reshape(-1) if np.ndim(a) == 1 else Y[:, c:c + k])
        c += k
    return out


class SketchSolveOracle(Oracle):
    """Sketch-and-solve linearizations with a fresh sketch at every linearization."""

    def __init__(self, problem, kind="countsketch", s=None, seed=0):
        super().__init__(problem)
        self.kind = kind
        self.s = s
        self.rng = np.random.default_rng(seed)

    def subproblem(self, F, J):
        SF, SJ = apply_sketch(self.kind, self.s, self.rng, F, J)
        nF, nSF = np.linalg.norm(F), np.linalg.norm(SF)
        c = nF / nSF if nSF > 0 else 1.0
        sub = NormSubproblem(c * SF, c * SJ)
        sub.fnorm = float(nF)  # calibrated: the sketched model equals f(y) at d = 0
        return sub


class PrecondSubproblem:
    """Three-squares subproblem solved by LSQR with a sketch-based preconditioner."""

    def __init__(self, F, J, SJ, tol=1e-12, maxiter=500):
        self.F, self.J = F, J
        self.fnorm = float(np.linalg.norm(F))
        _, sig, Vt = np.linalg.svd(SJ, full_matrices=False)
        self.sig, self.V = sig, Vt.T
        self.tol, self.maxiter = tol, maxiter
        self.iters = 0

    def three_squares(self, H, tau=None):
        tau = self.fnorm if tau is None else tau
        if tau == 0.0:
            return np.zeros(self.J.shape[1]), 0.0, 0.0
        lam = H * tau
        scale = 1.0 / np.sqrt(self.sig**2 + lam)
        V, J, sl = self.V, self.J, np.sqrt(lam)
        m, n = J.shape

        def mv(u):
            w = V @ (scale * u)
            return np.concatenate([J @ w, sl * w])

        def rmv(r):
            return scale * (V.T @ (J.T @ r[:m] + sl * r[m:]))

        A = LinearOperator((m + n, n), matvec=mv, rmatvec=rmv, dtype=float)
        out = lsqr(A, np.concatenate([-self.F, np.zeros(n)]), atol=self.tol, btol=self.tol,
                   iter_lim=self.maxiter)
        self.iters += out[2]
        d = V @ (scale * out[0])
        lin = float(np.linalg.norm(self.F + J @ d))
        gap = lin * max(0.0, 1.0 - lin / tau)
        return d, lin, gap

    def model(self, d):
        return float(np.linalg.norm(self.F + self.J @ d))


class SketchPrecondOracle(Oracle):
    """Exact three-squares steps (up to the LSQR tolerance) with sketch preconditioning."""

    def __init__(self, problem, s=None, seed=0, tol=1e-12):
        super().__init__(problem)
        self.s = s
        self.rng = np.random.default_rng(seed)
        self.tol = tol

    def subproblem(self, F, J):
        (SJ,) = apply_sketch("countsketch", self.s, self.rng, J)
        return PrecondSubproblem(F, J, SJ, self.tol)
