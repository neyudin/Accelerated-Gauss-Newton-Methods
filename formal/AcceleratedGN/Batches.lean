import Mathlib

/-!
# Batch schedules and variance recursions

* `geometric_total`: geometric batch schedules cost a constant multiple of the last batch;
* `power_total`: polynomial schedules `k^p` cost at most `N^(p+1)`;
* `recursive_variance_sum`: the loopless recursion `v_{k+1} ≤ (1-p) v_k + c_k` gives
  `∑_{k<N} v_k ≤ (v_0 + ∑ c_k)/p`;
* `mse_batch`: the batch size that makes a finite-population mean squared error at most `e²`.
-/

namespace AcceleratedGN.Batches

open Finset

theorem geometric_total {q : ℝ} (hq : 1 < q) (N : ℕ) :
    ∑ k ∈ range N, q^k ≤ q^N/(q-1) := by
  rw [geom_sum_eq (ne_of_gt hq)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

theorem power_total (p N : ℕ) : ∑ k ∈ range N, ((k:ℝ)+1)^p ≤ (N:ℝ)^(p+1) := by
  calc ∑ k ∈ range N, ((k:ℝ)+1)^p ≤ ∑ _k ∈ range N, (N:ℝ)^p := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.mp hk
        apply pow_le_pow_left₀ (by positivity)
        have : (k:ℝ)+1 ≤ N := by exact_mod_cast hk'
        exact this
    _ = (N:ℝ)^(p+1) := by rw [sum_const, card_range, nsmul_eq_mul, pow_succ]; ring

theorem recursive_variance_sum (v c : ℕ → ℝ) {p : ℝ} (hp : 0 < p) (hv : ∀ k, 0 ≤ v k)
    (h : ∀ k, v (k+1) ≤ (1-p)*v k + c k) (N : ℕ) :
    ∑ k ∈ range N, v k ≤ (v 0 + ∑ k ∈ range N, c k)/p := by
  rw [le_div_iff₀ hp]
  have key : ∀ n, p*∑ k ∈ range n, v k + v n ≤ v 0 + ∑ k ∈ range n, c k := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      nlinarith [h m]
  have := key N
  linarith [hv N]

/-- Sampling `b` of `T` components without replacement has mean squared error
`σ² (T-b)/(b (T-1))`. This batch is enough for the error bound `e²`. -/
theorem mse_batch {T b σ e : ℝ} (hT : 1 < T) (hb : 0 < b)
    (hbig : T*σ^2 ≤ b*(σ^2 + (T-1)*e^2)) :
    σ^2*(T-b)/(b*(T-1)) ≤ e^2 := by
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

end AcceleratedGN.Batches
