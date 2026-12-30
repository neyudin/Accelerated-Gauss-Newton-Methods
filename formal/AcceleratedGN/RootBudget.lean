import AcceleratedGN.SampleSchedule
import AcceleratedGN.FixedOracle

/-! Rounding the stopping time and the sample counts, with the zero-sample branch. -/

namespace AcceleratedGN.RootBudget

open Finset Real Set

noncomputable def localLength (τ ε : ℝ) := ⌈Real.logb 2 (τ/ε)⌉₊

theorem length_bounds {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) :
    let J := localLength τ ε
    τ/2^J ≤ ε ∧ (J:ℝ) ≤ max 0 (Real.logb 2 (τ/ε))+1 ∧
      (0 < J → (2:ℝ)^J < 2*τ/ε) := by
  by_cases h0 : τ=0
  · subst τ; simp [localLength]
    exact hε.le
  have hpos : 0 < τ/ε := div_pos (lt_of_le_of_ne hτ (Ne.symm h0)) hε
  let x := Real.logb 2 (τ/ε)
  let J := localLength τ ε
  have hx : x ≤ (J:ℝ) := Nat.le_ceil x
  have hle := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hpos).1 hx
  rw [Real.rpow_natCast] at hle
  refine ⟨(div_le_iff₀ (by positivity)).2 (by linarith [(div_le_iff₀ hε).1 hle]),?_,?_⟩
  · by_cases h : 0 ≤ x
    · exact (Nat.ceil_lt_add_one h).le.trans (by dsimp [x]; linarith [le_max_right 0 x])
    · have hj : J=0 := Nat.ceil_eq_zero.mpr (le_of_not_ge h)
      change (J:ℝ) ≤ _
      rw [hj,Nat.cast_zero]; linarith [le_max_left (0:ℝ) (Real.logb 2 (τ/ε))]
  · intro hj
    have hx0 : 0 < x := Nat.ceil_pos.mp hj
    have hceil := Nat.ceil_lt_add_one hx0.le
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hceil
    change (2:ℝ)^(J:ℝ) < 2^(x+1) at h
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num),Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) hpos] at h
    change (2:ℝ)^J < _
    convert h using 1; ring

theorem total_iterations {s τ ε U : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hU : τ ≤ U)
    {K : ℕ} (hK : (K:ℝ) ≤ 8/3*s+3) :
    ((K+localLength τ ε:ℕ):ℝ) ≤ 8/3*s+max 0 (Real.logb 2 (U/ε))+4 := by
  have h := (length_bounds hτ hε).2.1
  have hm : max 0 (Real.logb 2 (τ/ε)) ≤ max 0 (Real.logb 2 (U/ε)) := by
    rcases eq_or_lt_of_le hτ with he | hp
    · simp [← he]
    · exact max_le_max_left _ (Real.logb_le_logb_of_le (by norm_num) (div_pos hp hε)
        (div_le_div_of_nonneg_right hU hε.le))
  push_cast
  linarith

theorem tail_at_budget {q x : ℝ} (hx : 0 < x) (h : 2*Real.logb 2 (1/x) ≤ q) :
    (2:ℝ)^(-q/2) ≤ x := by
  have hb : -q/2 ≤ -(Real.logb 2 (1/x)) := by linarith
  have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb
  rwa [Real.rpow_neg (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by positivity),one_div,inv_inv] at ht

theorem reverse_scale {C τ ε : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε)
    {J : ℕ} (hJ : (2:ℝ)^J ≤ 2*τ/ε) :
    16*C*2^J/τ ≤ 32*C/ε := by
  apply (div_le_div_iff₀ hτ hε).2
  have h := (le_div_iff₀ hε).1 hJ
  nlinarith only [mul_le_mul_of_nonneg_left h hC]

/-- The early phase and the ceiling of every batch are billed explicitly; all local
costs use the same final tolerance after reverse summation. -/
theorem total_samples (K J : ℕ) (k : ℕ → ℝ) {p A cap early localMax jac : ℝ}
    (hp : 2 ≤ p) (hA : 0 ≤ A) (hcap : 0 ≤ cap) (he : 0 ≤ early) (hc : 0 ≤ localMax) (hj : 0 ≤ jac)
    (hk : ∀ i < J, 0 ≤ k i) (hkc : ∀ i < J, k i ≤ cap)
    (hkr : ∀ i < J, k i ≤ 2*A+2+2*((i:ℝ)+1)) :
    cap*K*(SampleSchedule.batch early:ℝ)+
      (∑ i ∈ range J, k i*(SampleSchedule.batch ((localMax*(1/2:ℝ)^(i+1))^p):ℝ))
      ≤ cap*K*early+(A+2)*localMax^p+cap*(K+J) ∧
    cap*(K+J)*(SampleSchedule.batch jac:ℝ) ≤ cap*(K+J)*(jac+1) := by
  have late := SampleSchedule.late_cost J k hp hc (by linarith : 0 ≤ 2*A+2) hkc hk hkr
  have e := mul_le_mul_of_nonneg_left (SampleSchedule.batch_bounds he).2.2 (show 0 ≤ cap*K by positivity)
  have coeff : (2*A+2)/3+8/9 ≤ A+2 := by linarith
  constructor
  · linarith only [e,late,mul_le_mul_of_nonneg_left coeff (Real.rpow_nonneg hc p)]
  · exact mul_le_mul_of_nonneg_left (SampleSchedule.batch_bounds hj).2.2 (by positivity)

theorem normalized_step {s next α β : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ α) (ha' : α ≤ 1/10) (hb : β ≤ 1/100)
    (h : ∀ t ∈ Icc (0:ℝ) 1, next ≤ (1-t+t*α)*s+t^2*s^2/2+2*β+α^2) :
    next ≤ RootSampling.envelope s := by
  apply RootSampling.global_step hs
  intro t ht
  have q := (sq_le_sq₀ ha (by norm_num : 0 ≤ (1/10:ℝ))).2 ha'
  nlinarith only [h t ht,q,hb,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' ht.1) hs]

end AcceleratedGN.RootBudget
