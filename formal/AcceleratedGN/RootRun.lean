import AcceleratedGN.RootStep

/-! The probability statement for the full sampled trajectory. Bad local residual
batches are numbered in reverse order, as in the sample-count proof. -/

namespace AcceleratedGN.RootRun

open MeasureTheory Set Finset

theorem guarantee {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℕ → ℝ) (s : ℕ → ℝ) (K J : ℕ) (jac early late : ℕ → Set Ω)
    {scale ε δ : ℝ} (hscale : 0 < scale) (hδ : 0 ≤ δ) (hN : 0 < K+J)
    (hf : ∀ ω i, 0 ≤ f ω i) (h0 : ∀ ω, scale*f ω 0 ≤ s 0)
    (hs : ∀ i < K, s (i+1)=RootSampling.envelope (s i))
    (hfirst : ∀ i < K, 1/6 < s i) (hstop : s K/scale/2^J ≤ ε)
    (hj : ∀ i < K+J, μ.real (jac i) ≤ δ/(4*((K+J:ℕ):ℝ)))
    (he : ∀ i < K, μ.real (early i) ≤ δ/(4*((K+J:ℕ):ℝ)))
    (hl : ∀ i < J, μ.real (late i) ≤ δ/4*(1/2:ℝ)^(i+1)+δ/(4*((K+J:ℕ):ℝ)))
    (global : ∀ ω i, i < K → ω ∉ jac i → ω ∉ early i → scale*f ω i ≤ s 0 →
      scale*f ω (i+1) ≤ RootSampling.envelope (scale*f ω i))
    (localStep : ∀ ω j, j < J → ω ∉ jac (K+j) → ω ∉ late (J-1-j) →
      f ω (K+j) ≤ s K/scale/2^j → f ω (K+j+1) ≤ (s K/scale/2^j)/2) :
    μ.real {ω | ¬ ((∀ i ≤ K, f ω i ≤ s i/scale) ∧ (∀ j ≤ J, f ω (K+j) ≤ s K/scale/2^j) ∧
      f ω (K+J) ≤ ε)} ≤ δ := by
  have fail := SampleSchedule.failure_budget μ jac early late K J hδ hN hj he hl
  apply (measureReal_mono _).trans fail
  intro ω hω
  by_contra good
  have h1 (i : ℕ) (hi : i < K+J) : ω ∉ jac i := fun bad ↦
    good (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,bad⟩)))
  have h2 (i : ℕ) (hi : i < K) : ω ∉ early i := fun bad ↦
    good (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,bad⟩)))
  have h3 (i : ℕ) (hi : i < J) : ω ∉ late i := fun bad ↦
    good (Or.inr (mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,bad⟩))
  exact hω (SampleSchedule.reaches s (f ω) K J hscale (h0 ω) (hf ω) hs hfirst
    (fun i hi ↦ global ω i hi (h1 i (by omega)) (h2 i hi))
    (fun j hj ↦ localStep ω j hj (h1 _ (by omega)) (h3 _ (by omega))) hstop)

end AcceleratedGN.RootRun
