import AcceleratedGN.Moments
import AcceleratedGN.Protocols

/-! Conditional on a base and a snapshot, the fresh corrections are iid. Their raw
second moment controls the variance of the corrected batch with leading constant one. -/
namespace AcceleratedGN.CorrectionVariance

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

theorem shifted (x : E) (Y : E → E) (hm : MemLp Y 2 μ) :
    (∫ y, ‖x+Y y‖^2 ∂μ)=‖x‖^2+2*⟪x,∫ y, Y y ∂μ⟫+∫ y, ‖Y y‖^2 ∂μ := by
  have hi := hm.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hinner : Integrable (fun y ↦ 2*⟪x,Y y⟫) μ := (hi.const_inner x).const_mul 2
  have hsq := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hcross : Integrable (fun y ↦ ‖x‖^2+2*⟪x,Y y⟫) μ := (integrable_const _).add hinner
  simp_rw [norm_add_sq_real]
  rw [integral_add hcross hsq,integral_add (integrable_const (‖x‖^2)) hinner,
    integral_const,integral_const_mul,integral_inner hi]
  simp

noncomputable def sumError (Y : E → E) : ℕ → E → ℝ
  | 0, x => ‖x‖^2
  | b+1, x => ∫ y, sumError Y b (x+Y y) ∂μ

theorem centered_sum (Y : E → E) (hm : MemLp Y 2 μ) (hmean : ∫ y, Y y ∂μ = 0) (b : ℕ) (x : E) :
    sumError μ Y b x = ‖x‖^2 + b*(∫ y, ‖Y y‖^2 ∂μ) := by
  induction b generalizing x with
  | zero => simp [sumError]
  | succ b ih =>
    simp only [sumError,ih]
    have hsq : Integrable (fun y ↦ ‖x+Y y‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm ((memLp_const x).add hm).aestronglyMeasurable).1 ((memLp_const x).add hm)
    rw [integral_add hsq (integrable_const _),shifted μ x Y hm,hmean,integral_const]
    simp; ring

/-- This holds for every correction law at the chosen base and snapshot. Apply it
with the Taylor radius for F, and with the Frobenius radius for J. -/
theorem batch {R : ℝ} (Y : E → E) (hm : MemLp Y 2 μ)
    (bound : ∀ᵐ y ∂μ, ‖Y y‖ ≤ R) {b : ℕ} (hb : 0 < b) :
    let m := ∫ y, Y y ∂μ
    sumError μ (fun y ↦ Y y-m) b 0/(b:ℝ)^2 ≤ R^2/b := by
  let m := ∫ y, Y y ∂μ
  have hi := hm.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hzero : (∫ y, Y y-m ∂μ)=0 := by rw [integral_sub hi (integrable_const _),integral_const]; simp [m]
  change sumError μ (fun y ↦ Y y-m) b 0/(b:ℝ)^2 ≤ R^2/b
  rw [centered_sum μ (fun y ↦ Y y-m) (hm.sub (memLp_const m)) hzero]
  have raw := integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm)
    (integrable_const (R^2)) (bound.mono fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have var := shifted μ (-m) Y hm
  simp_rw [show ∀ y, -m+Y y=Y y-m by intro y; abel] at var
  simp only [norm_neg,inner_neg_left,show (∫ y, Y y ∂μ)=m from rfl,real_inner_self_eq_norm_sq] at var
  simp only [integral_const,probReal_univ,one_smul] at raw
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
  have H : (∫ y, ‖Y y-m‖^2 ∂μ) ≤ R^2 := by linarith [sq_nonneg ‖m‖]
  have hpos : 0 < (b:ℝ) := by exact_mod_cast hb
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) hpos).2
  simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left H (sq_nonneg (b:ℝ))

end AcceleratedGN.CorrectionVariance
