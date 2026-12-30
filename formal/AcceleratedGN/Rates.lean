import AcceleratedGN.Probability
import AcceleratedGN.Protocols

/-! Closing the two-point probability bound, inverse-error budgets and local enclosures. -/

namespace AcceleratedGN.Rates

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

/-- Probability of the common observation transcript for independent component draws. -/
theorem common_transcript {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (miss : ι → Set Ω) (hind : iIndepSet miss μ) {π : ℝ}
    (h : ∀ i, μ.real (miss i)=1-π) :
    μ.real (⋂ i, miss i)=(1-π)^Fintype.card ι := by
  classical
  have hi := congrArg ENNReal.toReal (hind.meas_biInter (Finset.univ : Finset ι))
  simp only [Finset.mem_univ, iInter_true, ENNReal.toReal_prod] at hi
  change μ.real (⋂ i, miss i) = ∏ i, μ.real (miss i) at hi
  simpa only [h,Finset.prod_const,Finset.card_univ] using hi

theorem rare_centered_moment {π a t : ℝ} (hp : 0 < π) (hp1 : π ≤ 1)
    (ha : 0 ≤ a) (ht : 1 ≤ t) :
    (1-π)*a^t+π*|a/π-a|^t ≤ 2*a^t*π^(1-t) := by
  have ht₀ : 0 ≤ t := by linarith
  have hd : 0 ≤ a/π-a := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hp).mpr (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hp1)])
  rw [abs_of_nonneg hd]
  have hq := Real.rpow_le_rpow hd (show a/π-a ≤ a/π by linarith) ht₀
  rw [Real.div_rpow ha hp.le] at hq
  have hp₀ : 0 < π^t := Real.rpow_pos_of_pos hp _
  have hfactor : π^(1-t) = π/π^t := by rw [Real.rpow_sub hp, Real.rpow_one]
  have hfactor' : 1 ≤ π^(1-t) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hp1 (by linarith)
  have h := mul_le_mul_of_nonneg_left hq hp.le
  have hfirst : (1-π)*a^t ≤ a^t*π^(1-t) := by
    exact (show (1-π)*a^t ≤ a^t by nlinarith [mul_nonneg hp.le (Real.rpow_nonneg ha t)]).trans
      (by nlinarith [mul_nonneg (Real.rpow_nonneg ha t) (sub_nonneg.mpr hfactor')])
  have he : π*(a^t/π^t)=a^t*π^(1-t) := by rw [hfactor]; ring
  linarith

theorem rare_count {π δ : ℝ} (hp : 0 < π) (hp2 : π ≤ 1/2)
    (_hd : 0 < δ) (n : ℕ) (hrisk : (1-π)^n/2 ≤ δ) :
    Real.log (1/(2*δ))/(2*π) ≤ n := by
  have hπ : 0 < 1-π := by linarith
  have hlog := Real.log_le_log (pow_pos hπ n) (show (1-π)^n ≤ 2*δ by linarith)
  rw [Real.log_pow] at hlog
  have hm := Real.log_le_sub_one_of_pos (inv_pos.mpr hπ)
  rw [Real.log_inv] at hm
  have hcap : (1-π)⁻¹-1 ≤ 2*π := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hπ]
    nlinarith [mul_nonneg hp.le (show 0 ≤ 1-2*π by linarith)]
  rw [one_div,Real.log_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hlog,mul_le_mul_of_nonneg_left (hm.trans hcap) (Nat.cast_nonneg (α := ℝ) n)]

/-- A perturbed local scalar linearization fits the mixed-error interval oracle. -/
theorem nonlinear_enclosure {F R A t α η e d : ℝ} (hA : A ≠ 0)
    (hη : 0 ≤ η) (hval : |R-F| ≤ α+η*|F|)
    (hlin : |F-A*t| ≤ e*|t|+d) :
    |R/A-t| ≤ (α+(1+η)*d)/|A|+(η+(1+η)*e/|A|)*|t| := by
  have h₁ : |F| ≤ e*|t|+d+|A| * |t| := by
    simpa only [sub_add_cancel,abs_mul] using (abs_add_le (F-A*t) (A*t)).trans
      (add_le_add hlin (le_refl _))
  have h₂ := (abs_add_le (R-F) (F-A*t)).trans (add_le_add hval hlin)
  rw [sub_add_sub_cancel] at h₂
  rw [show R/A-t=(R-A*t)/A by field_simp,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hA)).mpr
  have hn := (abs_pos.mpr hA).ne'
  field_simp [hn]
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ hη]

/-- A sufficiently long accelerated epoch halves the gap under quadratic growth. -/
theorem restarted_epoch {old new radius M μ length : ℝ} (hμ : 0 < μ)
    (hold : 0 ≤ old) (hM : 0 ≤ M) (hs : 0 < length^2)
    (hgr : μ*radius ≤ 2*old) (hepoch : new ≤ 2*M*radius/length^2)
    (hlen : 8*M ≤ μ*length^2) : new ≤ old/2 := by
  apply hepoch.trans ((div_le_iff₀ hs).mpr _)
  apply le_of_mul_le_mul_left (a := μ) _ hμ
  nlinarith only [mul_le_mul_of_nonneg_left hgr hM,mul_le_mul_of_nonneg_right hlen hold]

/-- The local quadratic recurrence has doubly exponential decay from its basin. -/
theorem quadratic_phase (gap : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k, 0 ≤ gap k) (hs : ∀ k, gap (k+1) ≤ C*(gap k)^2) (n : ℕ) :
    C*gap n ≤ (C*gap 0)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      C*gap (n+1) ≤ (C*gap n)^2 := by nlinarith only [mul_le_mul_of_nonneg_left (hs n) hC]
      _ ≤ ((C*gap 0)^(2^n))^2 := pow_le_pow_left₀ (mul_nonneg hC (hg n)) ih 2
      _ = _ := by rw [← pow_mul,pow_succ 2]

end AcceleratedGN.Rates
