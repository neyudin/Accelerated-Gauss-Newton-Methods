import AcceleratedGN.Probability
import AcceleratedGN.Protocols

/-! Quantitative transfer from fixed directions to an entire affine residual subspace. -/

namespace AcceleratedGN.Sketch

open Set MeasureTheory Finset
open scoped RealInnerProductSpace

/-- A net bound for a symmetric Gram error.  The final relation identifies its norm
with a maximizing unit quadratic form on the finite-dimensional test subspace. -/
theorem from_net {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (T : X →L[ℝ] X) (net : Finset X) {x : X} {η : ℝ}
    (hx : ‖x‖=1) (hmax : ‖T‖ = |⟪T x,x⟫|) (cover : ∃ y ∈ net, ‖x-y‖ ≤ 1/4)
    (unit : ∀ y ∈ net, ‖y‖=1) (hnet : ∀ y ∈ net, |⟪T y,y⟫| ≤ η/2) : ‖T‖ ≤ η := by
  obtain ⟨y,hy,hd⟩ := cover
  have h₁ := abs_real_inner_le_norm (T (x-y)) x
  have h₂ := abs_real_inner_le_norm (T y) (x-y)
  rw [hx,mul_one] at h₁
  have hj := T.le_opNorm (x-y)
  have hy' := T.le_opNorm y
  rw [unit y hy,mul_one] at hy'
  have hbound := mul_le_mul_of_nonneg_left hd (norm_nonneg T)
  have h₂' := h₂.trans ((mul_le_mul_of_nonneg_right hy' (norm_nonneg _)).trans hbound)
  have h₁' := h₁.trans (hj.trans hbound)
  have he : ⟪T x,x⟫=⟪T (x-y),x⟫+⟪T y,x-y⟫+⟪T y,y⟫ := by rw [map_sub,inner_sub_left,inner_sub_right]; ring
  have h := (abs_add_le (⟪T (x-y),x⟫+⟪T y,x-y⟫) ⟪T y,y⟫).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add h₁' h₂')) (hnet y hy))
  rw [← he,← hmax] at h
  linarith

theorem gaussian_net_tail {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Finset ι) (bad : ι → Set Ω) (fail : Set Ω) {l η : ℝ} (d : ℕ)
    (hn : (N.card : ℝ) ≤ 9^d)
    (hs : fail ⊆ ⋃ i ∈ N, bad i)
    (hfixed : ∀ i ∈ N, μ.real (bad i) ≤ 2*Real.exp (-l*(η/2)^2/8))
    [IsProbabilityMeasure μ] :
    μ.real fail ≤ 2*9^d*Real.exp (-l*η^2/32) := by
  have hh := (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le N bad).trans
    (Finset.sum_le_sum hfixed))
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  have hex : -l*(η/2)^2/8 = -l*η^2/32 := by ring
  rw [hex] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_right hn (Real.exp_pos (-l*η^2/32)).le]

/-- A kernel direction removes both a residual and its Jacobian from every observation. -/
theorem blind_pair {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Y →L[ℝ] Z) {v : Y}
    (hv : S v=0) (x d : ℝ) :
    S ((x-d) • v) = S ((x+d) • v) ∧ S v=0 := by simp [hv]

end AcceleratedGN.Sketch
