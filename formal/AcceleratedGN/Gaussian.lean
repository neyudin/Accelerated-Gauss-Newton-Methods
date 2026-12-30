import Mathlib

/-! Exponential moments of squared Gaussian coordinates and the fixed-direction tail
bound used in the subspace embedding. -/

namespace AcceleratedGN.Gaussian

open scoped NNReal

open Real Set MeasureTheory ProbabilityTheory Finset

theorem square_mgf {s : ℝ} (hs : s < 1/2) :
    (∫ x : ℝ, exp (s*x^2) ∂gaussianReal 0 1) = (√(1-2*s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have e (x : ℝ) : gaussianPDFReal 0 1 x • exp (s*x^2) =
      (√(2*π))⁻¹ * exp (-(1/2-s)*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul,integral_gaussian]
  have h : 0 < 1-2*s := by linarith
  have h' : 0 < 1/2-s := by linarith
  have he : π/(1/2-s)=(2*π)/(1-2*s) := by field_simp
  rw [he, sqrt_div (by positivity)]
  field_simp

theorem chi_mgf (l : ℕ) {s : ℝ} (hs : s < 1/2) :
    (∫ x : Fin l → ℝ, exp (s*∑ i, x i^2) ∂Measure.pi (fun _ ↦ gaussianReal 0 1))
      = ((√(1-2*s))⁻¹)^l := by
  simp only [Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin l) (x : ℝ) ↦ exp (s*x^2))]
  simp [square_mgf hs]

theorem log_upper {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : log (1+t) ≤ t-t^2/4 := by
  let f := fun x : ℝ ↦ x-x^2/4-log (1+x)
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (1-x/2-1/(1+x)) x := by
    have h := (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 4)).sub
      (((hasDerivAt_id x).const_add 1).log (by change 1+x ≠ 0; linarith [hx.1])))
    convert h using 1 <;> first | rfl | (simp; ring)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith [hx.1])).2
    nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
  have h := hm (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num) ht ht.1
  simpa [f,sub_nonneg] using h

theorem log_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : log (1-t) ≤ -t-t^2/2 := by
  let f := fun x : ℝ ↦ -x-x^2/2-log (1-x)
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) t) : HasDerivAt f (-1-x+1/(1-x)) x := by
    have h := (((hasDerivAt_id x).neg.sub (((hasDerivAt_id x).pow 2).div_const 2)).sub
      (((hasDerivAt_id x).const_sub 1).log (by change 1-x ≠ 0; linarith [hx.2])))
    convert h using 1 <;> first | rfl | (simp; ring)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
    have h : 1+x ≤ 1/(1-x) := (le_div_iff₀ (by linarith [hx.2])).2 (by nlinarith [sq_nonneg x])
    linarith
  have h := hm (show (0:ℝ) ∈ Set.Icc 0 t from ⟨le_rfl,ht⟩) ⟨ht,le_rfl⟩ ht
  simpa [f,sub_nonneg] using h

/-- Chernoff bound in a form that works on any space carrying the Gaussian coordinate law. -/
theorem chi_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (energy : Ω → ℝ) (l : ℕ) (hm : ∀ s : ℝ, s < 1/2 →
      (∫ ω, exp (s*energy ω) ∂μ) = ((√(1-2*s))⁻¹)^l) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    μ.real {ω | |energy ω-l| > l*t} ≤ 2*exp (-l*t^2/8) := by
  have hsingle {s a : ℝ} (hs : s < 1/2)
      (hexpo : -s*a - (l:ℝ)/2*log (1-2*s) ≤ -l*t^2/8) :
      (if 0 ≤ s then μ.real {ω | a ≤ energy ω} else μ.real {ω | energy ω ≤ a})
      ≤ exp (-l*t^2/8) := by
    have harg : 0 < 1-2*s := by linarith
    have hi := Integrable.of_integral_ne_zero (μ := μ) (f := fun ω ↦ exp (s*energy ω))
      (by rw [hm s hs]; positivity)
    have he : ((√(1-2*s))⁻¹)^l = exp (-(l:ℝ)/2*log (1-2*s)) := by
      rw [← exp_log (show 0 < ((√(1-2*s))⁻¹)^l by positivity),log_pow,log_inv,log_sqrt harg.le]
      congr 1
      ring
    have hmg : mgf energy μ s = exp (-(l:ℝ)/2*log (1-2*s)) := (hm s hs).trans he
    have hcalc : exp (-s*a)*mgf energy μ s ≤ exp (-l*t^2/8) := by
      rw [hmg, ← exp_add]
      apply exp_le_exp.mpr
      linarith
    split_ifs with hsign
    · exact (measure_ge_le_exp_mul_mgf a hsign hi).trans hcalc
    · exact (measure_le_le_exp_mul_mgf a (le_of_not_ge hsign) hi).trans hcalc
  let up := t/(2*(1+t))
  let lo := -t/(2*(1-t))
  have hu : 0 < up := by dsimp [up]; positivity
  have hl : lo < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by linarith)
  have hup : 1-2*up=(1+t)⁻¹ := by dsimp [up]; field_simp; ring
  have hlo : 1-2*lo=(1-t)⁻¹ := by dsimp [lo]; field_simp [show 1-t ≠ 0 by linarith]; ring
  have uc : -up*((l:ℝ)*(1+t)) = -(l:ℝ)*t/2 := by dsimp [up]; field_simp
  have lc : -lo*((l:ℝ)*(1-t)) = (l:ℝ)*t/2 := by dsimp [lo]; field_simp [show 1-t ≠ 0 by linarith]
  have hU := hsingle (s := up) (a := (l:ℝ)*(1+t))
    (by have h := inv_pos.mpr (show 0<1+t by linarith); linarith)
    (by rw [hup,log_inv,uc]; nlinarith [mul_le_mul_of_nonneg_left (log_upper ⟨ht.le,ht1.le⟩) (Nat.cast_nonneg (α := ℝ) l)])
  have hL := hsingle (s := lo) (a := (l:ℝ)*(1-t)) (by linarith)
    (by rw [hlo,log_inv,lc]; nlinarith [mul_le_mul_of_nonneg_left (log_lower ht.le ht1) (Nat.cast_nonneg (α := ℝ) l),mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sq_nonneg t)])
  rw [ite_eq_left hu.le] at hU
  rw [ite_eq_right (not_le.mpr hl)] at hL
  have sub : {ω | |energy ω-l| > l*t} ⊆ {ω | (l:ℝ)*(1+t) ≤ energy ω} ∪ {ω | energy ω ≤ (l:ℝ)*(1-t)} := by
    intro ω h
    change (l:ℝ)*t < |energy ω-(l:ℝ)| at h
    rcases lt_abs.mp h with a|a
    · left; change (l:ℝ)*(1+t) ≤ energy ω; linarith
    · right; change energy ω ≤ (l:ℝ)*(1-t); linarith
  exact (measureReal_mono sub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hU hL).trans_eq (by ring)))

/-- Standard normal rows projected onto a fixed unit direction are independent N(0,1).
The squared normalized sketch norm is the energy divided by the number of rows. -/
theorem fixed_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) (hv : ‖v‖=1)
    (l : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (Measure.pi (fun _ : Fin l ↦ stdGaussian E)).real
      {rows | |(∑ i, (inner ℝ v (rows i))^2)-(l:ℝ)| > l*t}
    ≤ 2*exp (-l*t^2/8) := by
  let L := innerSL ℝ v
  have hp : MeasurePreserving L (stdGaussian E) (gaussianReal 0 1) := by
    refine ⟨L.continuous.measurable,?_⟩
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    simp [L,innerSL_apply_norm,hv]
  let μ := Measure.pi (fun _ : Fin l ↦ stdGaussian E)
  have hpi := measurePreserving_pi (fun _ : Fin l ↦ stdGaussian E) (fun _ ↦ gaussianReal 0 1)
    (fun _ ↦ hp)
  apply chi_tail μ _ l _ ht ht1
  intro s hs
  have hm : Continuous (fun x : Fin l → ℝ ↦ exp (s*∑ i, x i^2)) := by fun_prop
  have hi := integral_map (μ := μ) hpi.measurable.aemeasurable
    (f := fun x : Fin l → ℝ ↦ exp (s*∑ i, x i^2)) hm.aestronglyMeasurable
  rw [hpi.map_eq] at hi
  exact hi.symm.trans (chi_mgf l hs)

end AcceleratedGN.Gaussian
