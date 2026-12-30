import AcceleratedGN.Geometry
import Mathlib

/-! The feasible domain of a proper closed convex penalty is represented by its closed
epigraph. All differential estimates use only the segment between the two feasible points. -/

namespace AcceleratedGN.Composite

open Set

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Assumption A1, with a real-valued representative of the penalty on its effective domain. -/
structure Assumptions (C U : Set E) (F : E → V) (J : E → E →L[ℝ] V)
    (φ : V → ℝ) (g : E → ℝ) (L : ℝ) : Prop where
  feasible : C.Nonempty
  penalty_closed : IsClosed {p : E × ℝ | p.1 ∈ C ∧ g p.1 ≤ p.2}
  penalty_convex : ConvexOn ℝ C g
  loss_convex : ConvexOn ℝ univ φ
  loss_lipschitz : ∀ a b, |φ a - φ b| ≤ ‖a-b‖
  bounded_below : ∃ b : ℝ, ∀ x ∈ C, b ≤ φ (F x) + g x
  neighborhood : IsOpen U
  convex_neighborhood : Convex ℝ U
  contains : C ⊆ U
  curvature : 0 < L
  derivative : ∀ x ∈ U, HasFDerivAt F (J x) x
  lipschitz_derivative : ∀ x ∈ U, ∀ y ∈ U, ‖J x-J y‖ ≤ L*‖x-y‖

/-- Taylor estimate along a chord; the map need only be differentiable on the stated domain. -/
theorem taylor_at {U : Set E} (hU : Convex ℝ U) (F : E → V) (J : E → E →L[ℝ] V)
    {L : ℝ} (hF : ∀ x ∈ U, HasFDerivAt F (J x) x)
    (x h : E) (hx : x ∈ U) (hxh : x+h ∈ U)
    (hJ : ∀ w ∈ U, ‖J w-J x‖ ≤ L*‖w-x‖) :
    ‖F (x+h) - F x - J x h‖ ≤ L/2 * ‖h‖^2 := by
  let curve : ℝ → V := fun t ↦ F (x + t • h) - F x - t • J x h
  let boundary : ℝ → ℝ := fun t ↦ L / 2 * t ^ 2 * ‖h‖ ^ 2
  let boundaryDeriv : ℝ → ℝ := fun t ↦ L * t * ‖h‖ ^ 2
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • h ∈ U := by
    have hc := hU hx hxh (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    convert hc using 1; module
  have hcurve (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt curve ((J (x + t • h) - J x) h) t := by
    have hf := (hF _ (hmem t ht)).comp_hasDerivAt t (hline t)
    convert (hf.sub_const (F x)).sub ((hasDerivAt_id t).smul_const (J x h)) using 1 <;>
      first | rfl | simp [sub_apply]
  have hboundary (t : ℝ) : HasDerivAt boundary (boundaryDeriv t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const (‖h‖ ^ 2) using 1
    · rfl
    · dsimp [boundaryDeriv]
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(J (x + t • h) - J x) h‖ ≤ boundaryDeriv t := by
    calc
      _ ≤ ‖J (x + t • h) - J x‖ * ‖h‖ := (J (x + t • h) - J x).le_opNorm h
      _ ≤ (L * ‖x + t • h - x‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hJ _ (hmem t ⟨ht.1, ht.2.le⟩)) (norm_nonneg h)
      _ = boundaryDeriv t := by
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        dsimp [boundaryDeriv]
        ring
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := (0 : ℝ)) (b := 1)
    (fun t ht ↦ (hcurve t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hcurve t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (show ‖curve 0‖ ≤ boundary 0 by simp [curve, boundary])
    hboundary hbound (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  simpa [curve, boundary] using hmain

theorem taylor_on {U : Set E} (hU : Convex ℝ U) (F : E → V) (J : E → E →L[ℝ] V)
    {L : ℝ} (hF : ∀ x ∈ U, HasFDerivAt F (J x) x)
    (hJ : ∀ x ∈ U, ∀ y ∈ U, ‖J x-J y‖ ≤ L*‖x-y‖)
    (x h : E) (hx : x ∈ U) (hxh : x+h ∈ U) :
    ‖F (x+h) - F x - J x h‖ ≤ L/2*‖h‖^2 :=
  taylor_at hU F J hF x h hx hxh (fun w hw ↦ hJ w hw x hx)

theorem model_accuracy {C U : Set E} {F : E → V} {J : E → E →L[ℝ] V}
    {φ : V → ℝ} {g : E → ℝ} {L : ℝ} (a : Assumptions C U F J φ g L)
    {x z : E} (hx : x ∈ C) (hz : z ∈ C) :
    |(φ (F z) + g z) - (φ (F x + J x (z-x)) + g z)| ≤ L/2*‖z-x‖^2 := by
  have he : x + (z-x) = z := by abel
  have ht := taylor_on a.convex_neighborhood F J a.derivative a.lipschitz_derivative
    x (z-x) (a.contains hx) (by rw [he]; exact a.contains hz)
  rw [he] at ht
  rw [add_sub_add_right_eq_sub]
  exact (a.loss_lipschitz _ _).trans (by simpa [sub_add_eq_sub_sub] using ht)

/-- At a fixed point of the regularized model, quadratic growth cancels the regularizer
in the exact solve inequality. The converse uses positivity of the curvature. -/
theorem stationary_iff_fixed {C : Set E} {m : E → ℝ} {y z : E} {H : ℝ}
    (hH : 0 < H) (hy : y ∈ C)
    (hz : AcceleratedGN.Solves C (fun w ↦ m w + H/2*‖w-y‖^2) H 0 z) :
    IsMinOn m C y ↔ H • (y-z) = 0 := by
  constructor
  · intro h
    have hmin := h hz.1
    change m y ≤ m z at hmin
    have hq := hz.2 y hy
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, norm_sub_rev y z] at hq
    have hnorm : ‖z-y‖ = 0 := by
      by_contra hn
      nlinarith [mul_pos hH (sq_pos_of_ne_zero hn)]
    have he := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    simp [he]
  · intro h
    have he := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hH.ne')
    subst z
    intro w hw
    have hq := hz.2 w hw
    simpa using hq

end AcceleratedGN.Composite
