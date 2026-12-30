import AcceleratedGN.Probability

/-! Spending a confidence budget after adaptively chosen queries. -/

namespace AcceleratedGN.Confidence

open Set MeasureTheory Finset
open scoped ENNReal

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem marginal_of_conditional (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (bad : Set Ω) (hb : MeasurableSet[m₀] bad) (r : ℝ)
    (h : ∀ᵐ ω ∂μ, (μ[bad.indicator (fun _ ↦ (1:ℝ)) | m]) ω ≤ r) :
    μ.real bad ≤ r := by
  have hi := integral_mono_ae (integrable_condExp (μ := μ) (m := m)
    (f := bad.indicator (fun _ ↦ (1:ℝ)))) (integrable_const r) h
  rw [integral_condExp hm,integral_indicator_const (μ := μ) (1:ℝ) hb,integral_const] at hi
  simpa using hi

theorem telescoping_budget (δ : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, δ/(((i:ℝ)+1)*(i+2)) = δ-δ/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    field_simp
    ring

theorem simultaneous (bad : ℕ → Set Ω) (hb : ∀ i, MeasurableSet (bad i))
    (history : ℕ → MeasurableSpace Ω) (hm : ∀ i, history i ≤ m₀) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ∀ᵐ ω ∂μ, (μ[(bad i).indicator (fun _ ↦ (1:ℝ)) | history i]) ω ≤
          δ / (((i:ℝ)+1)*(i+2))) (n : ℕ) :
    μ.real (⋃ i ∈ Finset.range n, bad i) ≤ δ := by
  have hh := query_union μ bad _ (fun i ↦ marginal_of_conditional μ (history i)
    (hm i) (bad i) (hb i) _ (h i)) n
  rw [telescoping_budget] at hh
  linarith [div_nonneg hδ (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- The same allocation covers every future query, including additional validation attempts. -/
theorem all_queries (bad : ℕ → Set Ω) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ n, μ.real (⋃ i ∈ Finset.range n, bad i) ≤ δ) :
    μ.real (⋃ i, bad i) ≤ δ := by
  let A := fun n ↦ ⋃ i ∈ Finset.range n, bad i
  have hm : Monotone A := by
    intro n m hnm ω hω
    obtain ⟨i,hi,hiω⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm), hiω⟩
  have hu : (⋃ i, bad i) = ⋃ n, A n := by
    ext ω
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      exact Set.mem_iUnion.mpr ⟨i+1, Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),hi⟩⟩
    · intro hω
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
      obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hn
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hh : μ (⋃ i, bad i) ≤ ENNReal.ofReal δ := by
    rw [hu, hm.measure_iUnion]
    apply iSup_le
    intro n
    have hr := ENNReal.ofReal_le_ofReal (h n)
    simpa [A,Measure.real,ENNReal.ofReal_toReal,measure_ne_top] using hr
  simpa [Measure.real,ENNReal.toReal_ofReal hδ] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh)

end AcceleratedGN.Confidence
