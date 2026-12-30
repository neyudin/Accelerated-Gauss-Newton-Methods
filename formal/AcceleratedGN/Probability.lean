import AcceleratedGN.Oracle

/-! Probability bounds with actual probability measures and independent block events. -/

namespace AcceleratedGN

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem markov_block (loss : Ω → ℝ) {R m : ℝ} (hR : 0 < R) (hpos : ∀ ω, 0 ≤ loss ω)
    (hi : Integrable loss μ) (hm : ∫ ω, loss ω ∂μ ≤ m) :
    μ.real {ω | R ≤ loss ω} ≤ m/R := by
  apply (le_div_iff₀ hR).mpr
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hpos) hi R).trans hm

omit [IsProbabilityMeasure μ] in
theorem block_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (bad : ι → Set Ω)
    (hi : iIndepSet bad μ) {p : ℝ} (h : ∀ i, μ.real (bad i) ≤ p) (k : ℕ) :
    μ.real (⋃ s ∈ (Finset.univ : Finset ι).powersetCard k, ⋂ i ∈ s, bad i) ≤
      ((Fintype.card ι).choose k : ℝ)*p^k := by
  classical
  let sets := (Finset.univ : Finset ι).powersetCard k
  have hsingle (s : Finset ι) (hs : s ∈ sets) : μ.real (⋂ i ∈ s, bad i) ≤ p^k := by
    have he := congrArg ENNReal.toReal (hi.meas_biInter s)
    simp only [ENNReal.toReal_prod] at he
    change μ.real (⋂ i ∈ s, bad i) = ∏ i ∈ s, μ.real (bad i) at he
    rw [he]
    calc
      _ ≤ ∏ _i ∈ s, p := Finset.prod_le_prod₀ (fun i _ ↦ measureReal_nonneg) (fun i _ ↦ h i)
      _ = _ := by simp [Finset.mem_powersetCard.mp hs |>.2]
  calc
    _ ≤ _ := measureReal_biUnion_finset_le sets (fun s ↦ ⋂ i ∈ s, bad i)
    _ ≤ ∑ _s ∈ sets, p^k := Finset.sum_le_sum hsingle
    _ = _ := by simp [sets,Finset.card_powersetCard]

theorem expected_on_good_event (loss : Ω → ℝ) (bad : Set Ω) {bound cap δ : ℝ}
    (hm : MeasurableSet bad) (hi : Integrable loss μ) (hcap : 0 ≤ cap)
    (hbase : 0 ≤ bound) (herr : μ.real bad ≤ δ)
    (hg : ∀ ω ∉ bad, loss ω ≤ bound) (hb : ∀ ω ∈ bad, loss ω ≤ cap) :
    ∫ ω, loss ω ∂μ ≤ bound+δ*cap := by
  classical
  let penalty := bad.indicator (fun _ : Ω ↦ cap)
  have hint : Integrable penalty μ := (integrable_const cap).indicator hm
  have hmajor (ω : Ω) : loss ω ≤ bound + penalty ω := by
    by_cases h : ω ∈ bad
    · simpa [penalty,h] using (show loss ω ≤ bound+cap by linarith [hb ω h])
    · simpa [penalty,h] using hg ω h
  calc
    _ ≤ ∫ ω, bound + penalty ω ∂μ := integral_mono hi ((integrable_const bound).add hint) hmajor
    _ = bound + μ.real bad * cap := by
      rw [integral_add (integrable_const bound) hint,integral_const,integral_indicator_const cap hm]
      simp
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right herr hcap)

omit [IsProbabilityMeasure μ] in
/-- A finite union requires no independence between successively selected queries. -/
theorem query_union (bad : ℕ → Set Ω) (budget : ℕ → ℝ) (h : ∀ i, μ.real (bad i) ≤ budget i)
    (N : ℕ) : μ.real (⋃ i ∈ Finset.range N, bad i) ≤ ∑ i ∈ Finset.range N, budget i :=
  (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h i)

end AcceleratedGN
