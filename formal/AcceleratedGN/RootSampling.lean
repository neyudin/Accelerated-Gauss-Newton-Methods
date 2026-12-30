import AcceleratedGN.Probability
import AcceleratedGN.Rates

/-! The two phases of the sampled root method, the first entrance time and confidence
allocation for residual batches. The first phase is written in units of κ²/H. -/

namespace AcceleratedGN.RootSampling

open Set Finset MeasureTheory

noncomputable def envelope (s : ℝ) : ℝ :=
  if 9/10 ≤ s then s-3/8 else s/10 + s^2/2 + 3/100

theorem envelope_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ envelope s := by
  unfold envelope
  split_ifs <;> nlinarith [sq_nonneg s]

theorem envelope_monotone : MonotoneOn envelope (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hs := (sq_le_sq₀ hx hy).2 hxy
  unfold envelope
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · have hsq := (sq_le_sq₀ hx (by norm_num : 0 ≤ (9/10:ℝ))).2 (le_of_not_ge h1)
    nlinarith
  · linarith

theorem global_step {s next : ℝ} (_hs : 0 ≤ s)
    (h : ∀ t ∈ Icc (0:ℝ) 1, next ≤ (1-9*t/10)*s+t^2*s^2/2+3/100) :
    next ≤ envelope s := by
  unfold envelope
  split_ifs with hlarge
  · have hp : 0 < 10*s := by linarith
    have ht : 9/(10*s) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
    have he : (1-9*(9/(10*s))/10)*s+(9/(10*s))^2*s^2/2+3/100=s-3/8 := by
      field_simp [show s≠0 by linarith]; ring
    exact (h _ ht).trans_eq he
  · have h1 := h 1 ⟨by norm_num, le_rfl⟩
    nlinarith

theorem envelope_decreases {s : ℝ} (hs : 1/6 < s) : envelope s < s := by
  unfold envelope
  split_ifs with hb
  · linarith
  · nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ 9/10-s)]

/-- A relative residual error of τ/16 is sufficient once the normalized radius is ≤ 1/6. -/
theorem local_half {fnext f τ p q γ k kJ H : ℝ}
    (hτ : 0 ≤ τ) (hf : f ≤ τ) (hf0 : 0 ≤ f) (hp0 : 0 ≤ p) (hp : p ≤ τ/16)
    (_hq0 : 0 ≤ q) (hq : q ≤ k/10) (hk : 0 < k) (hkJ : 9*k/10 ≤ kJ)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1) (hH : 0 ≤ H) (hsmall : H*τ ≤ k^2/6)
    (h : fnext ≤ p + q*((f+γ*p)/kJ) + H/2*((f+γ*p)/kJ)^2) :
    fnext ≤ τ/2 := by
  have hj : 0 < kJ := by linarith
  have hv : f+γ*p ≤ 17*τ/16 := by nlinarith [mul_le_mul_of_nonneg_right hγ hp0]
  have hr : (f+γ*p)/kJ ≤ (17*τ/16)/(9*k/10) :=
    div_le_div₀ (by positivity) hv (by positivity) hkJ
  have hr0 : 0 ≤ (f+γ*p)/kJ := by positivity
  have hlin := mul_le_mul hq hr hr0 (by positivity : 0 ≤ k/10)
  have hquad := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr0 (hr0.trans hr)).2 hr) (show 0 ≤ H/2 by positivity)
  have e1 : (k/10)*((17*τ/16)/(9*k/10))=17*τ/144 := by field_simp; ring
  rw [e1] at hlin
  have e2 : H/2*((17*τ/16)/(9*k/10))^2 ≤ (50/81:ℝ)*(1/6)*(17/16)^2*τ := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hτ]
  linarith [hquad.trans e2]

theorem entrance (s : ℕ → ℝ) (hs : 0 ≤ s 0) (hstep : ∀ n, s (n+1)=envelope (s n)) :
    ∃ K : ℕ, s K ≤ 1/6 ∧ (∀ i < K, 1/6 < s i) ∧ (K:ℝ) ≤ 8/3*s 0+3 ∧
      (0 < K → (K:ℝ) ≤ 21*s 0) := by
  have hn (n : ℕ) : 0 ≤ s n := by
    induction n with
    | zero => exact hs
    | succ n ih => rw [hstep]; exact envelope_nonneg ih
  have hkeep {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 9/10) : envelope v ≤ 21/40 := by
    have hm := envelope_monotone hv (show (9/10:ℝ) ∈ Set.Ici (0:ℝ) by norm_num [Set.Ici]) h
    norm_num [envelope] at hm ⊢
    exact hm
  have cap (n : ℕ) : s n ≤ max (9/10) (s 0 - n*(3/8)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep]
      by_cases h : s n ≤ 9/10
      · exact (hkeep (hn n) h).trans ((by norm_num : (21/40:ℝ) ≤ 9/10).trans (le_max_left _ _))
      · have hi : s n ≤ s 0-n*(3/8) := (le_max_iff.mp ih).resolve_left h
        simp only [envelope, ite_eq_left (le_of_not_ge h)]
        apply le_trans _ (le_max_right _ _)
        rw [Nat.cast_succ]; linarith
  let n : ℕ := ⌊8/3*s 0⌋₊
  have hfloor : 8/3*s 0 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hcap : s n ≤ 9/10 := (cap n).trans (max_le le_rfl (by linarith))
  have h1 := hkeep (hn n) hcap
  have bound (i : ℕ) {v : ℝ} (hi : s i ≤ v) : s (i+1) ≤ envelope v := by
    rw [hstep]; exact envelope_monotone (hn i) ((hn i).trans hi) hi
  rw [← hstep] at h1
  have h2 := bound (n+1) h1
  have h3 := bound (n+2) h2
  have hhit : s (n+3) ≤ 1/6 := h3.trans (by norm_num [envelope])
  have exists_hit : ∃ n, s n ≤ 1/6 := ⟨_,hhit⟩
  classical
  let K := Nat.find exists_hit
  have hK : K ≤ n+3 := Nat.find_min' exists_hit hhit
  have hreal : (K:ℝ) ≤ 8/3*s 0+3 := by
    have h := Nat.floor_le (show 0 ≤ 8/3*s 0 by positivity)
    dsimp [n] at hK
    exact_mod_cast (show (K:ℝ) ≤ 8/3*s 0+3 by
      exact (by exact_mod_cast hK : (K:ℝ) ≤ (⌊8/3*s 0⌋₊:ℕ)+3).trans (by linarith))
  have hfirst (i : ℕ) (hi : i < K) : 1/6 < s i := lt_of_not_ge (Nat.find_min exists_hit hi)
  refine ⟨K,Nat.find_spec exists_hit,hfirst,hreal,?_⟩
  intro h
  linarith [hfirst 0 h]

/-- First-phase comparisons require nondegeneracy only inside the initial level set. -/
theorem compare_until (r s : ℕ → ℝ) (K : ℕ) (h0 : r 0 ≤ s 0) (hr : ∀ n, 0 ≤ r n)
    (hs : ∀ n < K, s (n+1)=envelope (s n))
    (hg : ∀ n < K, r n ≤ s 0 → r (n+1) ≤ envelope (r n))
    (hfirst : ∀ i < K, 1/6 < s i) :
    ∀ n ≤ K, r n ≤ s n ∧ s n ≤ s 0 := by
  intro n hn
  induction n with
  | zero => exact ⟨h0,le_rfl⟩
  | succ i ih =>
    obtain ⟨hr',hs'⟩ := ih (by omega)
    have hi : i < K := by omega
    rw [hs i hi]
    exact ⟨(hg i hi (hr'.trans hs')).trans (envelope_monotone (hr i) ((hr i).trans hr') hr'),
      (envelope_decreases (hfirst i hi)).le.trans hs'⟩

theorem local_schedule (f : ℕ → ℝ) {τ : ℝ} (J : ℕ) (h0 : f 0 ≤ τ)
    (hstep : ∀ j < J, f j ≤ τ/2^j → f (j+1) ≤ (τ/2^j)/2) :
    ∀ j ≤ J, f j ≤ τ/2^j := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have h := hstep j (by omega) (ih (by omega))
    simpa [pow_succ,div_div] using h

/-- Geometrically decreasing costs absorb the confidence factors of early residual batches. -/
theorem weighted_cost (a : ℝ) (ha : 0 ≤ a) (J : ℕ) :
    ∑ i ∈ range J, (a+2*((i:ℝ)+1))*(1/4:ℝ)^(i+1) ≤ a/3+8/9 := by
  induction J generalizing a with
  | zero => simp; positivity
  | succ J ih =>
    rw [Finset.sum_range_succ']
    have he (i : ℕ) : (a+2*((↑(i+1):ℝ)+1))*(1/4:ℝ)^(i+1+1)
        = (1/4)*((a+2+2*((i:ℝ)+1))*(1/4:ℝ)^(i+1)) := by push_cast; rw [pow_succ]; ring
    simp_rw [he]
    rw [← Finset.mul_sum]
    have h := ih (a+2) (by linarith)
    norm_num at *; linarith

theorem affine_root_decision {a ε k x : ℝ} (hk : 0 < k) (ha : ε < a) :
    (|k*x-a| ≤ ε → 0 < x) ∧ (|k*x+a| ≤ ε → x < 0) := by
  constructor <;> intro h
  · have hpos : 0 < k*x := by linarith [(abs_le.mp h).1]
    exact (mul_pos_iff_of_pos_left hk).mp hpos
  · have hneg : k*x < 0 := by linarith [(abs_le.mp h).2]
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hk.le hn)) hneg

end AcceleratedGN.RootSampling
