"""Numerical sanity checks of the one-step inequalities for inexact Gauss-Newton steps on
nondegenerate systems (phi = Euclidean norm, g = 0): the inexact step at a nondegenerate point,
the first bound of the theorem on inexact linearizations (b), and the lemma "One inexact step"
behind the sampling theorem. Usage: python3 check_new_lemmas.py"""
import numpy as np
from gnsteps import norm_step

rng = np.random.default_rng(0)


def make_system(n, m, L, rng):
    """F(x) = A e + (L/2) T[e, e], e = x - xs; the Jacobian A + L T[e] is L-Lipschitz
    because the Frobenius norm of the tensor T is one."""
    A = rng.standard_normal((m, n))
    T = rng.standard_normal((m, n, n))
    T = (T + T.transpose(0, 2, 1)) / 2
    T /= np.sqrt((T ** 2).sum())
    xs = rng.standard_normal(n)

    def F(x):
        e = x - xs
        return A @ e + 0.5 * L * np.einsum('ijk,j,k->i', T, e, e)

    def J(x):
        e = x - xs
        return A + L * np.einsum('ijk,k->ij', T, e)
    return F, J, xs


worst_N1 = worst_I1 = worst_len = worst_model = -np.inf
cnt = 0
for trial in range(6000):
    n = int(rng.integers(2, 7)); m = int(rng.integers(1, n + 1))
    L = 10 ** rng.uniform(-2, 1)
    F, J, xs = make_system(n, m, L, rng)
    u = xs + 10 ** rng.uniform(-3, 0.5) * rng.standard_normal(n)
    Fu, Ju = F(u), J(u)
    smin = np.linalg.svd(Ju, compute_uv=False)[-1]
    if smin < 1e-3:
        continue
    fu = np.linalg.norm(Fu)
    eF = 10 ** rng.uniform(-6, 0) * fu
    eJ = rng.uniform(0, 0.9) * smin
    dF = rng.standard_normal(m); dF *= eF / np.linalg.norm(dF)
    dJ = rng.standard_normal((m, n)); dJ *= eJ / np.linalg.norm(dJ, 2)
    Fh, Jh = Fu + dF, Ju + dJ
    H = L * rng.uniform(1.0, 4.0)
    d, lin = norm_step(Fh, Jh, H)
    z = u + d
    fz = np.linalg.norm(F(z))
    nu = smin - eJ
    # two-sided model bound | ||F(z)|| - ||F(u)+J(u)d|| | <= L/2 ||d||^2
    worst_model = max(worst_model, abs(fz - np.linalg.norm(Fu + Ju @ d)) - L / 2 * (d @ d))
    # step length  ||d|| <= (||F(u)|| + eF)/(smin - eJ)
    worst_len = max(worst_len, np.linalg.norm(d) - (fu + eF) / nu)
    # local bound (N1), gamma = 1, any H >= L
    rhs = eF + eJ / nu * (fu + eF) + H / (2 * nu ** 2) * (fu + eF) ** 2
    worst_N1 = max(worst_N1, (fz - rhs) / rhs)
    # global bound (I1), H >= 2L
    if H >= 2 * L:
        for t in np.linspace(0, 1, 21):
            rhs1 = ((1 - t * (1 - eJ / smin)) * fu + H * t ** 2 * fu ** 2 / (2 * smin ** 2)
                    + 2 * eF + eJ ** 2 / (2 * (H - L)))
            worst_I1 = max(worst_I1, (fz - rhs1) / rhs1)
    cnt += 1
# ---- one inexact step with the accuracies of the sampling schedule (Lemma "One inexact step")
def Bmap(s):
    return s - 0.375 if s >= 0.9 else s / 10 + s * s / 2 + 0.03


worst_i = worst_ii = -np.inf
cnt2 = 0
for trial in range(4000):
    n = int(rng.integers(2, 7)); m = int(rng.integers(1, n + 1))
    L = 10 ** rng.uniform(-2, 1)
    F, J, xs = make_system(n, m, L, rng)
    u = xs + 10 ** rng.uniform(-3, 0.7) * rng.standard_normal(n)
    Fu, Ju = F(u), J(u)
    kappa = np.linalg.svd(Ju, compute_uv=False)[-1]
    if kappa < 1e-3:
        continue
    H = L * rng.uniform(2.0, 5.0)
    fu = np.linalg.norm(Fu)
    eJ = rng.uniform(0, 1) * kappa / 10
    dJ = rng.standard_normal((m, n)); dJ *= eJ / np.linalg.norm(dJ, 2)
    # (i) global accuracy e_F <= kappa^2/(100 H)
    eF = rng.uniform(0, 1) * kappa ** 2 / (100 * H)
    dF = rng.standard_normal(m); dF *= eF / np.linalg.norm(dF)
    d, _ = norm_step(Fu + dF, Ju + dJ, H)
    s0 = H * fu / kappa ** 2
    s1 = H * np.linalg.norm(F(u + d)) / kappa ** 2
    worst_i = max(worst_i, s1 - Bmap(s0))
    # (ii) local accuracy: f(u) <= tau <= kappa^2/(6H), e_F <= tau/16  =>  f(z) <= tau/2
    tau = rng.uniform(0.05, 1.0) * kappa ** 2 / (6 * H)
    if fu <= tau:
        eF = rng.uniform(0, 1) * tau / 16
        dF = rng.standard_normal(m); dF *= eF / np.linalg.norm(dF)
        d, _ = norm_step(Fu + dF, Ju + dJ, H)
        worst_ii = max(worst_ii, np.linalg.norm(F(u + d)) - tau / 2)
        cnt2 += 1
print("one inexact step, part (i): max of s+ - B(s) :", worst_i)
print("one inexact step, part (ii): instances", cnt2, " max of f(z) - tau/2 :", worst_ii)
assert worst_i <= 1e-9 and worst_ii <= 1e-12
print("instances:", cnt)
print("max violation of the model bound       :", worst_model)
print("max violation of the step-length bound :", worst_len)
print("max relative violation of local bound  :", worst_N1)
print("max relative violation of global bound :", worst_I1)
assert worst_model <= 1e-9 and worst_len <= 1e-9 and worst_N1 <= 1e-9 and worst_I1 <= 1e-9
print("ALL PASSED")
