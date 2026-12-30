import AcceleratedGN.Models

/-! One accepted ordinary candidate, a comparator at a minimizer, and iteration bounds. -/

namespace AcceleratedGN

/-- A trial against the exact regularized optimizer gives the noisy descent inequality.
The variables s and t are the two step lengths. The certificate absorbs inner solve error. -/
theorem guard_descent {new old D p pv q s t ξ H : ℝ} (hH : 0 < H)
    (hmodel : new ≤ old - D + 2*p + 2*pv + q*t + q*s - H/4*s^2 + ξ)
    (hdrop : H/2*t^2 ≤ D) :
    new ≤ old - D/2 + 2*p + 2*pv + 2*q^2/H + ξ := by
  have hs := slope_absorption q s hH
  have ht := slope_absorption q t hH
  rw [show 2*q^2/H = 2*(q^2/H) by ring]
  linarith

theorem sharp_comparison {new best p pv q s d ξ H β : ℝ} (hH : 0 < H)
    (hmodel : new ≤ best + (H+β)/2*d^2 + 2*p + 2*pv + q*d + q*s - H/4*s^2 + ξ) :
    new - best ≤ (H+β)/2*d^2 + q*d + 2*p + 2*pv + q^2/H + ξ := by
  linarith [slope_absorption q s hH]

theorem quadratic_basin {gap newgap C κ d E : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hsharp : κ*d ≤ gap) (hm : newgap ≤ C*d^2 + E) :
    newgap ≤ C*(gap/κ)^2 + E := by
  have h := (le_div_iff₀ hκ).mpr (by linarith : d*κ ≤ gap)
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 2) hC) (le_refl E))

theorem pl_step {gap newgap D E μ : ℝ} (hpl : μ*gap ≤ D)
    (h : newgap ≤ gap - D/2 + E) : newgap ≤ (1-μ/2)*gap + E := by linarith

theorem pl_unroll (g e : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (i+1) ≤ c*g i + e i) (N : ℕ) :
    g N ≤ c^N*g 0 + ∑ i ∈ Finset.range N, c^(N-1-i)*e i := by
  induction N with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ c * g n + e n := h n
      _ ≤ c*(c^n*g 0 + ∑ i ∈ Finset.range n, c^(n-1-i)*e i) + e n := by gcongr
      _ = _ := by
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, pow_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have he : (∑ i ∈ Finset.range n, c * (c ^ (n - 1 - i) * e i)) =
            ∑ i ∈ Finset.range n, c ^ (n-i) * e i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hx : n-i = (n-1-i)+1 := by omega
          rw [hx, pow_succ]
          ring
        rw [he]
        ring

/-- Telescoping includes the reference gap and each error at the iteration where it is paid. -/
theorem telescope (f d e : ℕ → ℝ) (h : ∀ i, f (i+1) + d i ≤ f i + e i) (N : ℕ) :
    f N + ∑ i ∈ Finset.range N, d i ≤ f 0 + ∑ i ∈ Finset.range N, e i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [h n]

theorem stationarity_sum (f G e : ℕ → ℝ) {M fstar : ℝ} (hM : 0 < M)
    (hs : ∀ i, f (i+1) + (G i)^2/(4*M) ≤ f i + e i) (hfloor : ∀ i, fstar ≤ f i)
    (N : ℕ) : ∑ i ∈ Finset.range N, (G i)^2 ≤ 4*M*(f 0 - fstar +
      ∑ i ∈ Finset.range N, e i) := by
  have h := telescope f (fun i ↦ (G i)^2/(4*M)) e hs N
  rw [← Finset.sum_div] at h
  have h' : (∑ i ∈ Finset.range N, (G i)^2)/(4*M) ≤ f 0 - fstar +
      ∑ i ∈ Finset.range N, e i := by linarith [hfloor N]
  have := (div_le_iff₀ (show 0 < 4*M by positivity)).mp h'
  linarith

end AcceleratedGN
