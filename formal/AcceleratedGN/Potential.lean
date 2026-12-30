import Mathlib

/-!
# The one-step potential inequality with measured models

The accelerated Gauss--Newton method computes the ordinary step `z` and the auxiliary step `v`
from the same measured linearization. The measured model is used consistently at `z` and at
the mixed point `w = (1-a) x + a v`. Therefore oracle errors enter only at the comparison point
`x̂ = (1-a) x + a x*`, as `e_F + a e_J ‖x* - v_old‖`, and through the acceptance test as `β`.
This is the source of the different roles of residual and Jacobian errors.

The theorem `potential_step` combines the six elementary inequalities. The weighted telescoping
sum with a nondecreasing momentum curvature is `AcceleratedGN.accelerated_rate`.

The second part contains the three facts about the quadratic surrogate of the Euclidean norm
used by the accelerated three-squares method.
-/

namespace AcceleratedGN.Potential

theorem potential_step {fz fnew fprev fstar Φx Φs gx gv gs mhz mhw Qφ Pstar Ptrue
    a θ H M s vl R0 R1 Dx ρ r β ξx ξv eF eJ : ℝ}
    (hHM : H ≤ M)
    (htest : fz ≤ mhz + (1-θ)*H/2*s^2 + β)
    (hx : mhz + H/2*s^2 ≤ mhw + H/2*a^2*vl^2 + ξx)
    (hw : mhw ≤ Qφ + (1-a)*gx + a*gv)
    (hv : Qφ + a*gv + M/2*a^2*vl^2 ≤ Pstar + a*gs + M/2*a^2*R0^2 - M/2*a^2*R1^2 + ξv)
    (hmeas : Pstar ≤ Ptrue + eF + a*eJ*R0)
    (hpair : Ptrue ≤ (1-a)*Φx + a*Φs + ρ/2*a*(1-a)*Dx^2 + r/2*a^2*R0^2)
    (hprev : fprev = Φx + gx) (hstar : fstar = Φs + gs) (hkeep : fnew ≤ fz) :
    fnew - fstar + M/2*a^2*R1^2 ≤ (1-a)*(fprev - fstar) + M/2*a^2*R0^2
      + ρ/2*a*(1-a)*Dx^2 + r/2*a^2*R0^2 + β + ξx + ξv + eF + a*eJ*R0 - θ*H/2*s^2 := by
  have hmono : H/2*a^2*vl^2 ≤ M/2*a^2*vl^2 := by
    have : 0 ≤ a^2*vl^2 := by positivity
    nlinarith
  subst hprev hstar
  nlinarith [hmono]

/-- The quadratic surrogate of the norm at the level `τ` exceeds the norm by `(τ-l)²/(2τ)`. -/
theorem ts_identity {τ l : ℝ} (hτ : 0 < τ) : τ/2 + l^2/(2*τ) = l + (τ-l)^2/(2*τ) := by
  field_simp
  ring

/-- The surrogate error at a point whose linearized residual differs from the level by `e`. -/
theorem ts_upper {τ l e : ℝ} (hτ : 0 < τ) (he : |τ - l| ≤ e) :
    τ/2 + l^2/(2*τ) ≤ l + e^2/(2*τ) := by
  rw [ts_identity hτ]
  have h2 : (τ-l)^2 ≤ e^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have := div_le_div_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 2*τ)
  linarith

/-- The duality gap `l (1 - l/τ)` of a three-squares solve never exceeds `τ/4`. -/
theorem ts_certificate_bound {τ l : ℝ} (hτ : 0 < τ) : l*(1 - l/τ) ≤ τ/4 := by
  have : τ/4 - l*(1-l/τ) = (τ/2 - l)^2/τ := by field_simp; ring
  have : 0 ≤ (τ/2 - l)^2/τ := by positivity
  linarith

/-- The certificate vanishes exactly at the fixed point of the secular equation. -/
theorem ts_certificate_zero {τ l : ℝ} (hτ : 0 < τ) (hl : l = τ) : l*(1 - l/τ) = 0 := by
  subst hl
  field_simp
  ring

end AcceleratedGN.Potential
