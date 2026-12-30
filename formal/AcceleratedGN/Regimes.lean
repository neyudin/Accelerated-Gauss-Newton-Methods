import Mathlib

/-!
# Convergence regimes of a prox-linear step

* `leb_step`: under the linearized error bound, the step from a point with gap `δ` has gap at
  most `Γ δ`, where `Γ δ = δ - κ²/(2H)` above the threshold `κ²/H` and `Γ δ = H δ²/(2κ²)` below.
* `gamma_monotone`: this bound is nondecreasing, so it transfers to the accelerated method.
* `leb_count`: the normalized gaps reach the quadratic basin after `2 u₀ - 1` steps and then
  decay doubly exponentially.
* `sharp_epoch`, `restart_sum`: one restart stage halves the gap, and the stage lengths sum to
  at most `(4 + 2√2) √(H δ₀ / κ²)`.
-/

namespace AcceleratedGN.Regimes

/-- The one-step bound under the linearized error bound with constant `κ`. -/
noncomputable def gamma (H κ δ : ℝ) : ℝ :=
  if κ^2 ≤ H*δ then δ - κ^2/(2*H) else H*(max δ 0)^2/(2*κ^2)

/-- Minimizing the comparison bound over the trial weight `t ∈ [0,1]`. -/
theorem leb_step {H κ δ δ' : ℝ} (hH : 0 < H) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → δ' ≤ (1-t)*δ + H*t^2*δ^2/(2*κ^2)) :
    δ' ≤ gamma H κ δ := by
  unfold gamma
  have hκ2 : 0 < κ^2 := by positivity
  split_ifs with hc
  · have hHδ : 0 < H*δ := lt_of_lt_of_le hκ2 hc
    have hδpos : 0 < δ := by
      by_contra hn
      push Not at hn
      nlinarith
    set t := κ^2/(H*δ) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hHδ).mpr hc
    have := h t ht0 ht1
    have key : (1-t)*δ + H*t^2*δ^2/(2*κ^2) = δ - κ^2/(2*H) := by
      rw [ht]
      field_simp
      ring
    linarith
  · have := h 1 zero_le_one le_rfl
    rw [max_eq_left hδ]
    simpa using this

/-- The one-step bound is nondecreasing in the gap. -/
theorem gamma_monotone {H κ : ℝ} (hH : 0 < H) (hκ : 0 < κ) : Monotone (gamma H κ) := by
  intro δ₁ δ₂ h12
  have hκ2 : 0 < κ^2 := by positivity
  have hq : ∀ {a b : ℝ}, a ≤ b → H*(max a 0)^2/(2*κ^2) ≤ H*(max b 0)^2/(2*κ^2) := by
    intro a b hab
    have hm : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    have h0 : 0 ≤ max a 0 := le_max_right _ _
    have hsq : (max a 0)^2 ≤ (max b 0)^2 := pow_le_pow_left₀ h0 hm 2
    have := mul_le_mul_of_nonneg_left hsq hH.le
    exact div_le_div_of_nonneg_right this (by positivity)
  unfold gamma
  split_ifs with h1 h2 h2
  · linarith
  · exact absurd (le_trans h1 (by nlinarith)) h2
  · -- δ₁ below the threshold, δ₂ above it
    have hthr : κ^2/H ≤ δ₂ := by rw [div_le_iff₀ hH]; linarith
    have hb : H*(max δ₁ 0)^2/(2*κ^2) ≤ H*(max (κ^2/H) 0)^2/(2*κ^2) := by
      apply hq
      rw [le_div_iff₀ hH]
      push Not at h1
      linarith
    have hval : H*(max (κ^2/H) 0)^2/(2*κ^2) = κ^2/H - κ^2/(2*H) := by
      rw [max_eq_left (by positivity)]
      field_simp
      ring
    have : κ^2/H - κ^2/(2*H) ≤ δ₂ - κ^2/(2*H) := by linarith
    linarith
  · exact hq h12

/-- Below the threshold the normalized gap `u = H δ / κ²` is squared and halved. -/
theorem gamma_below {H κ δ : ℝ} (hH : 0 < H) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hlt : H*δ < κ^2) :
    H*gamma H κ δ/κ^2 = (H*δ/κ^2)^2/2 := by
  unfold gamma
  split_ifs with h
  · exact absurd h (not_le.mpr hlt)
  · rw [max_eq_left hδ]
    field_simp

/-- Above the threshold the normalized gap decreases by one half. -/
theorem gamma_above {H κ δ : ℝ} (hH : 0 < H) (hκ : 0 < κ) (hge : κ^2 ≤ H*δ) :
    H*gamma H κ δ/κ^2 = H*δ/κ^2 - 1/2 := by
  unfold gamma
  simp only [hge, ↓reduceIte]
  field_simp

/-- Complexity count in normalized gaps. After `K ≥ 2 u₀ - 1` steps the gap is in the
quadratic basin, and `j` further steps give `u ≤ 2 (1/2)^(2^j)`. -/
theorem leb_count (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (h1 : ∀ k, 1 ≤ u k → u (k+1) ≤ u k - 1/2) (h2 : ∀ k, u k < 1 → u (k+1) ≤ (u k)^2/2)
    (K j : ℕ) (hK : 2*u 0 ≤ K + 1) : u (K+j) ≤ 2*(1/2)^(2^j) := by
  -- once below one, always below one
  have stay : ∀ m i, u m < 1 → u (m+i) < 1 := by
    intro m i hm
    induction i with
    | zero => simpa using hm
    | succ i ih =>
      have := h2 (m+i) ih
      have h0 := hu (m+i)
      rw [← add_assoc]
      nlinarith
  -- the first phase ends after at most K steps
  have hKlt : u K < 1 := by
    by_contra hge
    push Not at hge
    have hall : ∀ i ≤ K, 1 ≤ u i := by
      intro i hi
      by_contra hlt
      push Not at hlt
      have := stay i (K-i) hlt
      rw [Nat.add_sub_cancel' hi] at this
      linarith
    have hdec : ∀ i ≤ K, u i ≤ u 0 - i/2 := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have := h1 i (hall i (by omega))
        have := ih (by omega)
        push_cast
        linarith
    have := hdec K le_rfl
    linarith
  -- doubly exponential decay
  have quad : ∀ i, u (K+i) < 1 ∧ u (K+i) ≤ 2*(1/2)^(2^i) := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using hKlt, by norm_num; linarith⟩
    | succ i ih =>
      refine ⟨stay K (i+1) hKlt, ?_⟩
      have hs := h2 (K+i) ih.1
      have h0 := hu (K+i)
      have hb : (u (K+i))^2 ≤ (2*(1/2)^(2^i))^2 := pow_le_pow_left₀ h0 ih.2 2
      rw [← add_assoc]
      calc u (K+i+1) ≤ (u (K+i))^2/2 := hs
        _ ≤ (2*(1/2:ℝ)^(2^i))^2/2 := by linarith
        _ = 2*(1/2)^(2^(i+1)) := by rw [pow_succ 2 i, pow_mul]; ring
  exact (quad j).2

/-- A restart stage of length `k` halves the gap under sharp growth. -/
theorem sharp_epoch {new δ R H κ k : ℝ} (hH : 0 ≤ H) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hk : 0 < k) (hnew : new*k^2 ≤ 2*H*R^2) (hsharp : κ*R ≤ δ) (hlen : 4*H*δ ≤ κ^2*k^2) :
    new ≤ δ/2 := by
  have hκR : (κ*R)^2 ≤ δ^2 := pow_le_pow_left₀ (by positivity) hsharp 2
  have hpos : 0 < k^2*κ^2 := by positivity
  have hA : new*k^2*κ^2 ≤ 2*H*δ^2 := by nlinarith [mul_le_mul_of_nonneg_left hκR hH]
  have hB : 2*H*δ^2 ≤ δ/2*(k^2*κ^2) := by nlinarith [mul_le_mul_of_nonneg_left hlen hδ]
  have : new*(k^2*κ^2) ≤ δ/2*(k^2*κ^2) := by nlinarith
  exact le_of_mul_le_mul_right this hpos

/-- The geometric series behind the restart count: `∑ (1/√2)^s ≤ 2 + √2`. -/
theorem geometric_sqrt_half (S : ℕ) :
    ∑ s ∈ Finset.range S, (Real.sqrt (1/2))^s ≤ 2 + Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt (1/2) = Real.sqrt 2/2 := by
    rw [show (1:ℝ)/2 = 2/4 by norm_num, Real.sqrt_div' 2 (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr0 : 0 ≤ Real.sqrt 2/2 := by positivity
  have hsq2 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2' : Real.sqrt 2 < 2 := by nlinarith
  have hr1 : Real.sqrt 2/2 < 1 := by linarith
  rw [hs, geom_sum_eq (ne_of_lt hr1)]
  have hpow : 0 ≤ (Real.sqrt 2/2)^S := pow_nonneg hr0 S
  have hden : Real.sqrt 2/2 - 1 < 0 := by linarith
  rw [div_le_iff_of_neg hden]
  nlinarith

/-- Total length of the stages that are longer than one step. -/
theorem restart_sum (c : ℝ) (hc : 0 ≤ c) (S : ℕ) :
    ∑ s ∈ Finset.range S, 2*Real.sqrt (c*(1/2)^s) ≤ (4 + 2*Real.sqrt 2)*Real.sqrt c := by
  have hpow : ∀ s : ℕ, Real.sqrt ((1/2:ℝ)^s) = (Real.sqrt (1/2))^s := by
    intro s
    induction s with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hterm : ∀ s : ℕ, 2*Real.sqrt (c*(1/2)^s) = 2*Real.sqrt c*(Real.sqrt (1/2))^s := by
    intro s
    rw [Real.sqrt_mul hc, hpow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have := geometric_sqrt_half S
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  nlinarith

end AcceleratedGN.Regimes
