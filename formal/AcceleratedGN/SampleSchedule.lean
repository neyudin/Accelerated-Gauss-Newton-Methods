import AcceleratedGN.RootSampling
import AcceleratedGN.Confidence

/-! Confidence, accuracy and sample counts for the two-phase root schedule.
Local batches in sums are indexed in reverse: i=0 is the last local step. -/

namespace AcceleratedGN.SampleSchedule

open Finset Set MeasureTheory

noncomputable def blocks (x : ℝ) : ℕ := 2*⌈(x-1)/2⌉₊+1
noncomputable def batch (x : ℝ) : ℕ := max 1 ⌈x⌉₊

theorem rounding {x : ℝ} (hx : 1 ≤ x) :
    Odd (blocks x) ∧ x ≤ (blocks x:ℝ) ∧ (blocks x:ℝ) < x+2 := by
  refine ⟨⟨_,rfl⟩,?_,?_⟩ <;> unfold blocks <;> push_cast
  · linarith [Nat.le_ceil ((x-1)/2)]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ (x-1)/2 by linarith)]

theorem batch_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 < batch x ∧ x ≤ (batch x:ℝ) ∧ (batch x:ℝ) ≤ x+1 := by
  refine ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..),?_,?_⟩
  · exact (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right 1 ⌈x⌉₊))
  · simp only [batch,Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hx).le

theorem batch_accuracy {c ε p : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hp : 0 < p) :
    c / (batch ((c/ε)^p):ℝ)^(1/p) ≤ ε := by
  let b := batch ((c/ε)^p)
  have hb := batch_bounds (Real.rpow_nonneg (div_nonneg hc hε.le) p)
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hc hε.le) p) hb.2.1 (by positivity : 0 ≤ 1/p)
  rw [← Real.rpow_mul (div_nonneg hc hε.le),show p*(1/p)=1 by field_simp,Real.rpow_one] at hr
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hb.1) _)).2
  linarith [(div_le_iff₀ hε).1 hr]

theorem dyadic_sum (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^(i+1)=1-(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem failure_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (jac early late : ℕ → Set Ω) (K J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hN : 0 < K+J)
    (hj : ∀ i < K+J, μ.real (jac i) ≤ δ/(4*((K+J:ℕ):ℝ))) 
    (he : ∀ i < K, μ.real (early i) ≤ δ/(4*((K+J:ℕ):ℝ)))
    (hl : ∀ i < J, μ.real (late i) ≤ δ/4*(1/2:ℝ)^(i+1)+δ/(4*((K+J:ℕ):ℝ))) :
    μ.real ((⋃ i ∈ range (K+J), jac i) ∪ (⋃ i ∈ range K, early i) ∪ (⋃ i ∈ range J, late i)) ≤ δ := by
  let N := K+J
  let cost := δ/(4*(N:ℝ))
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have bounds (f : ℕ → Set Ω) (n : ℕ) (u : ℕ → ℝ) (h : ∀ i < n, μ.real (f i) ≤ u i) :
      μ.real (⋃ i ∈ range n, f i) ≤ ∑ i ∈ range n, u i :=
    (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i hi ↦ h i (mem_range.mp hi))
  have bj := bounds jac N (fun _ ↦ cost) hj
  have be := bounds early K (fun _ ↦ cost) he
  have bl := bounds late J (fun i ↦ δ/4*(1/2:ℝ)^(i+1)+cost) hl
  simp only [sum_const,card_range,nsmul_eq_mul] at bj be
  rw [sum_add_distrib,← mul_sum,dyadic_sum] at bl
  simp only [sum_const,card_range,nsmul_eq_mul] at bl
  have hn : (N:ℝ)*cost=δ/4 := by dsimp [cost]; field_simp
  have hkj : (K:ℝ)*cost+J*cost=(N:ℝ)*cost := by dsimp [N]; push_cast; ring
  have hprob := (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add bj be)) bl)
  linarith only [hprob,hkj,hn,mul_nonneg (show 0 ≤ δ/4 by positivity) (show 0 ≤ (1/2:ℝ)^J by positivity),hδ]

/-- The accuracy implication on every outcome on which all oracle radii hold. -/
theorem reaches (s f : ℕ → ℝ) (K J : ℕ) {scale ε : ℝ} (hscale : 0 < scale)
    (h0 : scale*f 0 ≤ s 0) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i < K, s (i+1)=RootSampling.envelope (s i))
    (hfirst : ∀ i < K, 1/6 < s i)
    (hglobal : ∀ i < K, scale*f i ≤ s 0 → scale*f (i+1) ≤ RootSampling.envelope (scale*f i))
    (hlocal : ∀ j < J, f (K+j) ≤ s K/scale/2^j → f (K+j+1) ≤ (s K/scale/2^j)/2)
    (hstop : s K/scale/2^J ≤ ε) :
    (∀ i ≤ K, f i ≤ s i/scale) ∧ (∀ j ≤ J, f (K+j) ≤ s K/scale/2^j) ∧ f (K+J) ≤ ε := by
  have h1 := RootSampling.compare_until (fun i ↦ scale*f i) s K h0
    (fun i ↦ mul_nonneg hscale.le (hf i)) hs hglobal hfirst
  have hs' (i : ℕ) (hi : i ≤ K) : f i ≤ s i/scale :=
    (le_div_iff₀ hscale).2 (by linarith [(h1 i hi).1])
  have h2 := RootSampling.local_schedule (fun j ↦ f (K+j)) J (by simpa using hs' K le_rfl)
    (fun j hj h ↦ by simpa [Nat.add_assoc] using hlocal j hj h)
  exact ⟨hs',h2,(h2 J le_rfl).trans hstop⟩

/-- The exponent t/(t-1) is at least two, so reversed batch costs decay by at least 4⁻ⁱ. -/
theorem late_cost (J : ℕ) (k : ℕ → ℝ) {p c A cap : ℝ} (hp : 2 ≤ p)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hcap : ∀ i < J, k i ≤ cap)
    (hk : ∀ i < J, 0 ≤ k i) (hk' : ∀ i < J, k i ≤ A+2*((i:ℝ)+1)) :
    ∑ i ∈ range J, k i*(batch ((c*(1/2:ℝ)^(i+1))^p):ℝ)
      ≤ c^p*(A/3+8/9)+J*cap := by
  have hb (i : ℕ) : ((1/2:ℝ)^(i+1))^p ≤ (1/4:ℝ)^(i+1) := by
    have hr : 0 < (1/2:ℝ)^(i+1) := by positivity
    have hle : (1/2:ℝ)^(i+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := Real.rpow_le_rpow_of_exponent_ge hr hle hp
    rw [Real.rpow_two,← pow_mul, Nat.mul_comm, pow_mul] at h
    norm_num at h ⊢
    exact h
  have per (i : ℕ) (hi : i ∈ range J) : k i*(batch ((c*(1/2:ℝ)^(i+1))^p):ℝ)
      ≤ c^p*((A+2*((i:ℝ)+1))*(1/4:ℝ)^(i+1))+cap := by
    have hi' := mem_range.mp hi
    have h := (batch_bounds (Real.rpow_nonneg (by positivity : 0 ≤ c*(1/2:ℝ)^(i+1)) p)).2.2
    rw [Real.mul_rpow hc (by positivity)] at h
    have hcost := mul_le_mul_of_nonneg_left h (hk i hi')
    have h1 := mul_le_mul (hk' i hi') (hb i) (Real.rpow_nonneg (by positivity) p) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc p)
    rw [Real.mul_rpow hc (by positivity)]
    linarith only [hcost,h2,hcap i hi']
  have H := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left (RootSampling.weighted_cost _ hA J)
    (Real.rpow_nonneg hc p)) _)

end AcceleratedGN.SampleSchedule
