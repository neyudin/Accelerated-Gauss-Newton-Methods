import Mathlib

/-!
# Weighted sums for the interpolation weights `a_k = 2/(k+1)`

With `k = i + 1`, the inverse squared weight is `(i+2)²/4`. The final bound multiplies the
weighted error sum by `a_N² = 4/(N+1)²`. The four lemmas below give the factors used in the
paper:

* `inv_sq_sum_ge`: `∑_{k ≤ N} (k+1)²/4 ≥ N(N+1)(2N+1)/24`, which gives the `1/N³` stationarity
  estimate;
* `value_factor`: value errors are multiplied by at most `(N+3)/3`, so they accumulate;
* `slope_factor`: slope errors enter with the extra factor `a_k`, and their total factor is at
  most `9/8`, so they do not accumulate;
* `pair_factor`, `chord_factor`: the factors of the pair and weak-convexity constants.
-/

namespace AcceleratedGN.Weights

open Finset

theorem inv_sq_sum_eq (N : ℕ) :
    ∑ i ∈ range N, ((i:ℝ)+2)^2/4 = ((N:ℝ)*(2*N^2+9*N+13))/24 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem inv_sq_sum_ge (N : ℕ) :
    (N:ℝ)*(N+1)*(2*N+1)/24 ≤ ∑ i ∈ range N, ((i:ℝ)+2)^2/4 := by
  rw [inv_sq_sum_eq]
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith [sq_nonneg (N:ℝ)]

theorem value_factor (N : ℕ) :
    4/((N:ℝ)+1)^2 * ∑ i ∈ range N, ((i:ℝ)+2)^2/4 ≤ ((N:ℝ)+3)/3 := by
  rw [inv_sq_sum_eq]
  have hpos : (0:ℝ) < ((N:ℝ)+1)^2 := by positivity
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [sq_nonneg (N:ℝ), mul_nonneg hN (sq_nonneg (N:ℝ))]

theorem slope_sum_eq (N : ℕ) :
    ∑ i ∈ range N, ((i:ℝ)+2)^2/4 * (2/((i:ℝ)+2)) = (N:ℝ)*(N+3)/4 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have : ((n:ℝ)+2) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

theorem slope_factor (N : ℕ) :
    4/((N:ℝ)+1)^2 * ∑ i ∈ range N, ((i:ℝ)+2)^2/4 * (2/((i:ℝ)+2)) ≤ 9/8 := by
  rw [slope_sum_eq]
  have hpos : (0:ℝ) < ((N:ℝ)+1)^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [sq_nonneg ((N:ℝ)-3)]

theorem pair_factor (N : ℕ) :
    4/((N:ℝ)+1)^2 * ∑ _i ∈ range N, (1:ℝ) ≤ 4/((N:ℝ)+1) := by
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hpos : (0:ℝ) < (N:ℝ)+1 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

theorem chord_sum_eq (N : ℕ) :
    ∑ i ∈ range N, (i:ℝ)/2 = (N:ℝ)*(N-1)/4 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem chord_factor (N : ℕ) :
    4/((N:ℝ)+1)^2 * ∑ i ∈ range N, (i:ℝ)/2 ≤ 1 := by
  rw [chord_sum_eq]
  have hpos : (0:ℝ) < ((N:ℝ)+1)^2 := by positivity
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [div_mul_eq_mul_div, div_le_one hpos]
  nlinarith

/-- The accelerated value bound: `M a_N² R²/2 = 2 M R²/(N+1)²` for `a_N = 2/(N+1)`. -/
theorem final_weight (M R : ℝ) (N : ℕ) :
    M*(2/((N:ℝ)+1))^2*R^2/2 = 2*M*R^2/((N:ℝ)+1)^2 := by
  have : ((N:ℝ)+1) ≠ 0 := by positivity
  field_simp

end AcceleratedGN.Weights
