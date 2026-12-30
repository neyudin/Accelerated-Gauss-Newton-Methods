import LongTails.Proofs.GaussNewtonMajorization
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Certified errors for the residual model and for a shifted three-squares solve. -/

namespace AcceleratedGN

open scoped RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The separate intercept and slope radii propagate through a Lipschitz outer function. -/
theorem affine_error (φ : V → ℝ) (r r' : V) (A A' : E →L[ℝ] V) (d : E)
    {K p q : ℝ} (hK : 0 ≤ K) (hφ : ∀ u v, |φ u - φ v| ≤ K * ‖u - v‖)
    (hr : ‖r' - r‖ ≤ p) (hA : ‖A' - A‖ ≤ q) :
    |φ (r' + A' d) - φ (r + A d)| ≤ K * (p + q * ‖d‖) := by
  apply (hφ _ _).trans
  apply mul_le_mul_of_nonneg_left _ hK
  have he : r' + A' d - (r + A d) = (r' - r) + (A' - A) d := by
    simp only [sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hr (((A' - A).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg d))))

/-- A certified validation value dominates the true value at any accepted candidate. -/
theorem validation {f value p U : ℝ} (he : |value - f| ≤ p) (ht : value + p ≤ U) :
    f ≤ U := by
  have := (abs_le.mp he).1
  linarith

/-- The backtracking comparison must pass once the local curvature covers twice the slope. -/
theorem backtracking {f value pv model approx p q s H β : ℝ}
    (hval : value - f ≤ pv) (hmod : f ≤ model + β / 2 * s^2)
    (herr : model - approx ≤ p + q*s) (hH : 2*β ≤ H) :
    value + pv ≤ approx + H/4*s^2 + p + q*s + 2*pv := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg s)]

/-- Young's inequality in the units of the Jacobian error. -/
theorem slope_absorption (q t : ℝ) {H : ℝ} (hH : 0 < H) :
    q*t ≤ H/4*t^2 + q^2/H := by
  apply (mul_le_mul_iff_of_pos_right hH).mp
  field_simp
  nlinarith [sq_nonneg (H*t-2*q)]

/-- The norm-model comparison obtained from a feasible dual vector. -/
theorem norm_certificate {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (J : X →L[ℝ] Y) (r : Y) (d w : X)
    (u : Y) {H : ℝ} (hu : ‖u‖ ≤ 1) (hshift : ∀ z, ⟪u,J z⟫ = -H * ⟪d,z⟫) :
    ‖r + J d‖ + H/2*‖d‖^2 ≤ ‖r + J w‖ + H/2*‖w‖^2 - H/2*‖w-d‖^2
      + (‖r + J d‖ - ⟪u,r + J d⟫) := by
  have hnorm := mul_le_mul_of_nonneg_right hu (norm_nonneg (r + J w))
  rw [one_mul] at hnorm
  have h := (real_inner_le_norm u (r + J w)).trans hnorm
  rw [inner_add_right, hshift] at h
  rw [inner_add_right, hshift, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm d w]
  linarith

theorem three_squares_gap {s τ : ℝ} (hτ : 0 < τ) :
    s - s^2/τ = s*(1-s/τ) := by field_simp

end AcceleratedGN
