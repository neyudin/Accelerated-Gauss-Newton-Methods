import Mathlib

/-! The dimension-free heavy-tail estimate for iid Hilbert-space averages. -/

namespace AcceleratedGN.Moments

open MeasureTheory Set
open scoped ENNReal

universe u
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem clarkson (x y : X) {p : ℝ} (hp : 0 ≤ p) (h2 : p ≤ 2) :
    ‖x+y‖^p + ‖x-y‖^p ≤ 2*(‖x‖^p+‖y‖^p) := by
  have s₀ : 0 ≤ p/2 := by linarith
  have s₁ : p/2 ≤ 1 := by linarith
  have hc := (Real.concaveOn_rpow s₀ s₁).2 (show ‖x+y‖^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg _))
    (show ‖x-y‖^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg _))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  have he (t : ℝ) (ht : 0 ≤ t) : (t^2)^(p/2) = t^p := by
    rw [← Real.rpow_natCast_mul ht]
    norm_num
    congr 1
    ring
  have hpar := parallelogram_law_with_norm ℝ x y
  rw [show (1:ℝ)/2*‖x+y‖^2+1/2*‖x-y‖^2 = ‖x‖^2+‖y‖^2 by linarith,
    he _ (norm_nonneg _),he _ (norm_nonneg _)] at hc
  have hsub := Real.rpow_add_le_add_rpow (a := ‖x‖^2) (b := ‖y‖^2)
    (sq_nonneg _) (sq_nonneg _) s₀ s₁
  rw [he _ (norm_nonneg _),he _ (norm_nonneg _)] at hsub
  linarith

omit [InnerProductSpace ℝ X] in
theorem pair_difference (y z : X) {p : ℝ} (hp : 1 ≤ p) :
    ‖y-z‖^p ≤ (2:ℝ)^(p-1)*(‖y‖^p+‖z‖^p) := by
  apply (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) (by linarith : 0 ≤ p)).trans
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖y‖₊ ‖z‖₊ hp

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Jensen after subtracting an independent centered copy. -/
theorem subtract_centered (x : X) {p : ℝ} (hp : 1 ≤ p)
    (hm : MemLp (fun z : X ↦ z) (ENNReal.ofReal p) μ) (hz : ∫ z, z ∂μ = 0) :
    ‖x‖^p ≤ ∫ z, ‖x-z‖^p ∂μ := by
  have hp₀ : 0 ≤ p := by linarith
  have hq : 1 ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.ofReal_le_ofReal hp
  have hf : MemLp (fun z : X ↦ x-z) (ENNReal.ofReal p) μ := (memLp_const x).sub hm
  have hi : Integrable (fun z : X ↦ x-z) μ := hf.integrable hq
  have hi' : Integrable (fun z : X ↦ ‖x-z‖^p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀] using hf.integrable_norm_rpow'
  have he := norm_integral_le_integral_norm (μ := μ) (fun z : X ↦ x-z)
  rw [integral_sub (integrable_const x) (hm.integrable hq),hz,sub_zero,integral_const] at he
  simp only [probReal_univ,one_smul] at he
  apply (Real.rpow_le_rpow (norm_nonneg _) he hp₀).trans
  apply (convexOn_rpow hp).map_integral_le _ isClosed_Ici
    (Filter.Eventually.of_forall fun z ↦ norm_nonneg (x-z)) hi.norm hi'
  exact (Real.continuous_rpow_const (by linarith)).continuousOn

omit [BorelSpace X] in
/-- Symmetrizing one new iid sample gives a bound uniform in the previous partial sum. -/
theorem add_centered (x : X) {p : ℝ} (hp : 1 ≤ p) (h2 : p ≤ 2)
    (hm : MemLp (fun z : X ↦ z) (ENNReal.ofReal p) μ) (hz : ∫ z, z ∂μ = 0) :
    (∫ y, ‖x+y‖^p ∂μ) ≤ ‖x‖^p + (2:ℝ)^p * ∫ y, ‖y‖^p ∂μ := by
  let q := ENNReal.ofReal p
  have hp₀ : 0 ≤ p := by linarith
  have convertI {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
      {f : Ω → X} (h : MemLp f q ν) : Integrable (fun a ↦ ‖f a‖^p) ν := by
    simpa [q, hp₀] using h.integrable_norm_rpow'
  have hf : MemLp (fun z : X × X ↦ z.1) q (μ.prod μ) := hm.comp_measurePreserving measurePreserving_fst
  have hs : MemLp (fun z : X × X ↦ z.2) q (μ.prod μ) := hm.comp_measurePreserving measurePreserving_snd
  let A := fun z : X × X ↦ ‖x+(z.1-z.2)‖^p
  let B := fun z : X × X ↦ ‖x-(z.1-z.2)‖^p
  let D := fun z : X × X ↦ ‖z.1-z.2‖^p
  have ia : Integrable A (μ.prod μ) := convertI ((memLp_const x).add (hf.sub hs))
  have ib : Integrable B (μ.prod μ) := convertI ((memLp_const x).sub (hf.sub hs))
  have idif : Integrable D (μ.prod μ) := convertI (hf.sub hs)
  have hj : (∫ y, ‖x+y‖^p ∂μ) ≤ ∫ z, A z ∂μ.prod μ := by
    rw [integral_prod _ ia]
    apply integral_mono (convertI ((memLp_const x).add hm)) ia.integral_prod_left
    intro y
    simpa [A,add_sub_assoc] using subtract_centered μ (x+y) hp hm hz
  have hswap : (∫ z, B z ∂μ.prod μ) = ∫ z, A z ∂μ.prod μ := by
    rw [← integral_prod_swap (μ := μ) (ν := μ) A]
    congr 1
    funext z
    dsimp [A,B]
    congr 2
    abel
  have hcl : (∫ z, A z+B z ∂μ.prod μ) ≤ ∫ z, 2*(‖x‖^p+D z) ∂μ.prod μ :=
    integral_mono (ia.add ib) (((integrable_const _).add idif).const_mul 2)
      (fun z ↦ clarkson x (z.1-z.2) hp₀ h2)
  rw [integral_add ia ib,hswap,integral_const_mul,integral_add (integrable_const _) idif,
    integral_const] at hcl
  simp only [probReal_univ,one_smul] at hcl
  have hdif : (∫ z, D z ∂μ.prod μ) ≤ (2:ℝ)^(p-1)*((∫ z, ‖z.1‖^p ∂μ.prod μ) +
      (∫ z, ‖z.2‖^p ∂μ.prod μ)) := by
    rw [← integral_add (convertI hf) (convertI hs), ← integral_const_mul]
    apply integral_mono idif (((convertI hf).add (convertI hs)).const_mul _)
    exact fun z ↦ pair_difference z.1 z.2 hp
  rw [integral_fun_fst (fun x : X ↦ ‖x‖^p), integral_fun_snd (fun x : X ↦ ‖x‖^p)] at hdif
  simp only [probReal_univ,one_smul] at hdif
  have he : (2:ℝ)^(p-1)*2=2^p := by rw [← Real.rpow_add_one (by norm_num)]; simp
  nlinarith only [hj, hcl, hdif, congrArg (fun t : ℝ ↦ t*(∫ z, ‖z‖^p ∂μ)) he]

noncomputable def iidMoment (p : ℝ) : ℕ → X → ℝ≥0∞
  | 0, x => ENNReal.ofReal (‖x‖^p)
  | n+1, x => ∫⁻ y, iidMoment p n (x+y) ∂μ

omit [BorelSpace X] in
/-- Product integration against n independent copies of the centered law. -/
theorem iid_moment_bound {p : ℝ} (hp : 1 ≤ p) (h2 : p ≤ 2)
    (hm : MemLp (fun z : X ↦ z) (ENNReal.ofReal p) μ) (hz : ∫ z, z ∂μ = 0)
    (n : ℕ) (x : X) :
    iidMoment μ p n x ≤ ENNReal.ofReal (‖x‖^p) +
      n • ENNReal.ofReal ((2:ℝ)^p * ∫ z, ‖z‖^p ∂μ) := by
  let C := ENNReal.ofReal ((2:ℝ)^p * ∫ z, ‖z‖^p ∂μ)
  have hp₀ : 0 ≤ p := by linarith
  induction n generalizing x with
  | zero => simp [iidMoment]
  | succ k ih =>
    have hf : MemLp (fun y : X ↦ x+y) (ENNReal.ofReal p) μ := (memLp_const x).add hm
    have hi : Integrable (fun y : X ↦ ‖x+y‖^p) μ := by
      simpa only [ENNReal.toReal_ofReal hp₀] using hf.integrable_norm_rpow'
    calc
      iidMoment μ p (k+1) x ≤ ∫⁻ y, ENNReal.ofReal (‖x+y‖^p) + k • C ∂μ :=
        lintegral_mono fun y ↦ ih (x+y)
      _ = ENNReal.ofReal (∫ y, ‖x+y‖^p ∂μ) + k • C := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
          ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ ENNReal.ofReal (‖x‖^p+(2:ℝ)^p * ∫ y, ‖y‖^p ∂μ) + k • C :=
        add_le_add (ENNReal.ofReal_le_ofReal (add_centered μ x hp h2 hm hz)) le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (by positivity) (integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)),
          succ_nsmul]
        dsimp [C]
        ac_rfl

end AcceleratedGN.Moments
