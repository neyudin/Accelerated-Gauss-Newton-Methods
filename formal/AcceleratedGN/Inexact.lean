import Mathlib

/-!
# The acceptance test with an inexact oracle

At a base point `u` the oracle returns a measured model `m̂` whose error against the true model
`m` is at most `p + q ‖w - u‖` (residual error `p`, Jacobian error `q`, both in loss units),
and measured values with error at most `pv`. The computed point `z` solves the subproblem with
curvature `H` up to `ξ`, and it passes the test `f̂ z ≤ m̂ z + (1-θ) H/2 ‖z-u‖² + β`.

* `test_passes`: with the allowance `β ≥ p + pv + q²/(2c)` the test is passed by every curvature
  with `(1-θ) H ≥ L + c`; hence backtracking stops.
* `inexact_descent`: an accepted point decreases the objective by half of the model decrease
  at the reference curvature `Hb ≥ H`, up to the additive error `p + pv + β + q²/Hb + ξ`.
* `relative_step`, `geometric_floor`: relative value errors change the contraction factor and
  leave only the absolute part of the error as an accuracy floor.
-/

namespace AcceleratedGN.Inexact

/-- The allowance makes the test pass at every sufficiently large curvature. -/
theorem test_passes {fz fzh mz mhz p pv q s L c H θ β : ℝ} (hc : 0 < c)
    (hval : fzh ≤ fz + pv) (hmodel : fz ≤ mz + L/2*s^2) (hmeas : mz ≤ mhz + p + q*s)
    (hβ : p + pv + q^2/(2*c) ≤ β) (hH : L + c ≤ (1-θ)*H) :
    fzh ≤ mhz + (1-θ)*H/2*s^2 + β := by
  have hyoung : q*s ≤ q^2/(2*c) + c/2*s^2 := by
    have h1 : 0 ≤ (q - c*s)^2/(2*c) := by positivity
    have h2 : (q - c*s)^2/(2*c) = q^2/(2*c) - q*s + c/2*s^2 := by field_simp; ring
    linarith
  have hs2 : (L + c)/2*s^2 ≤ (1-θ)*H/2*s^2 := by
    have := mul_le_mul_of_nonneg_right hH (sq_nonneg s)
    linarith
  nlinarith

/-- Descent of an accepted point. `T` is the exact prox-linear point at the reference curvature
`Hb`, `t = ‖T - u‖`, and `D = f u - m T - Hb/2 t²` is the model decrease at that curvature. -/
theorem inexact_descent {fz fzh mhz mhT mT fu D p pv q t s ξ H Hb β θ : ℝ}
    (hHb : 0 < Hb) (hHH : H ≤ Hb)
    (hval : fz ≤ fzh + pv)
    (htest : fzh ≤ mhz + (1-θ)*H/2*s^2 + β)
    (hsolve : mhz + H/2*s^2 ≤ mhT + H/2*t^2 + ξ)
    (hmeas : mhT ≤ mT + p + q*t)
    (hdec : mT + Hb/2*t^2 = fu - D)
    (hdrop : Hb/2*t^2 ≤ D) :
    fz ≤ fu - D/2 + p + pv + β + q^2/Hb + ξ - θ*H/2*s^2 := by
  have hyoung : q*t ≤ Hb/4*t^2 + q^2/Hb := by
    have h1 : 0 ≤ (Hb*t - 2*q)^2/(4*Hb) := by positivity
    have h2 : (Hb*t - 2*q)^2/(4*Hb) = Hb/4*t^2 - q*t + q^2/Hb := by field_simp; ring
    linarith
  have hHt : H/2*t^2 ≤ Hb/2*t^2 := by
    have := mul_le_mul_of_nonneg_right hHH (sq_nonneg t)
    linarith
  nlinarith

/-- With exact data the accepted point decreases the objective by the full model decrease. -/
theorem exact_descent {fz mz mT fu D s t H Hb θ : ℝ} (hHH : H ≤ Hb)
    (htest : fz ≤ mz + (1-θ)*H/2*s^2)
    (hsolve : mz + H/2*s^2 ≤ mT + H/2*t^2)
    (hdec : mT + Hb/2*t^2 = fu - D) :
    fz ≤ fu - D - θ*H/2*s^2 := by
  have hHt : H/2*t^2 ≤ Hb/2*t^2 := by
    have := mul_le_mul_of_nonneg_right hHH (sq_nonneg t)
    linarith
  nlinarith

/-- A relative value error proportional to the current objective changes the contraction. -/
theorem relative_step {δ δ' fstar l c α η : ℝ}
    (h : δ' ≤ (1-l)*δ + c*(α + η*(δ + fstar))) :
    δ' ≤ (1 - l + c*η)*δ + c*(α + η*fstar) := by
  nlinarith

/-- A perturbed contraction converges geometrically to the floor `e/(1-r)`. -/
theorem geometric_floor (g : ℕ → ℝ) {r e : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (he : 0 ≤ e)
    (h : ∀ i, g (i+1) ≤ r*g i + e) (N : ℕ) :
    g N ≤ r^N*g 0 + e/(1-r) := by
  have h1r : 0 < 1 - r := by linarith
  induction N with
  | zero =>
    have : 0 ≤ e/(1-r) := div_nonneg he h1r.le
    simp only [pow_zero, one_mul]
    linarith
  | succ n ih =>
    have := h n
    have hstep : r*g n ≤ r*(r^n*g 0 + e/(1-r)) := mul_le_mul_of_nonneg_left ih hr0
    have key : r*(r^n*g 0 + e/(1-r)) + e = r^(n+1)*g 0 + e/(1-r) := by
      field_simp
      ring
    linarith

end AcceleratedGN.Inexact
