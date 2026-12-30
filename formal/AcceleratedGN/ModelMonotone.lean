import Mathlib

/-!
# Monotonicity of the model decrease in the curvature

For a convex model `m` and curvature `H`, the model decrease is
`D_H(x) = sup_z (m x - m z - H/2 ‖z - x‖²)`. Two facts are used in the paper.

* `decrease_antitone`: each term decreases with `H`, so `D_H` is nonincreasing.
* `scaled_decrease`: `H D_H` is nondecreasing. Pointwise, the term at `z` for curvature `H` is
  dominated by the term at `x + (H/H')(z-x)` for curvature `H'`.

The second fact lets a model Polyak--Łojasiewicz inequality stated at one curvature be used at
every larger curvature.
-/

namespace AcceleratedGN.ModelMonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem decrease_antitone (m : E → ℝ) (x z : E) {H H' : ℝ} (h : H ≤ H') :
    m x - m z - H'/2*‖z-x‖^2 ≤ m x - m z - H/2*‖z-x‖^2 := by
  nlinarith [sq_nonneg ‖z-x‖]

theorem scaled_decrease (m : E → ℝ) (hm : ConvexOn ℝ Set.univ m) (x z : E) {H H' : ℝ}
    (hH : 0 < H) (hHH : H ≤ H') :
    H*(m x - m z - H/2*‖z-x‖^2) ≤
      H'*(m x - m (x + (H/H')•(z-x)) - H'/2*‖(x + (H/H')•(z-x)) - x‖^2) := by
  have hH' : 0 < H' := lt_of_lt_of_le hH hHH
  set t := H/H' with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hH').mpr hHH
  have hpt : x + t•(z-x) = (1-t)•x + t•z := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have hconv := hm.2 (Set.mem_univ x) (Set.mem_univ z) (by linarith : 0 ≤ 1-t) ht0
    (by ring : (1-t)+t = 1)
  rw [← hpt] at hconv
  simp only [smul_eq_mul] at hconv
  have hnorm : ‖(x + t•(z-x)) - x‖^2 = t^2*‖z-x‖^2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, mul_pow]
  rw [hnorm]
  have htH : H'*t = H := by rw [ht]; field_simp
  have hsq : H'*(H'/2*(t^2*‖z-x‖^2)) = H/2*(H*‖z-x‖^2) := by
    have : H'*(H'/2*(t^2*‖z-x‖^2)) = (H'*t)^2/2*‖z-x‖^2 := by ring
    rw [this, htH]; ring
  have hlin : H'*(m x - m (x + t•(z-x))) ≥ H*(m x - m z) := by
    have h1 : m x - m (x + t•(z-x)) ≥ t*(m x - m z) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hH'.le
    calc H*(m x - m z) = H'*t*(m x - m z) := by rw [htH]
      _ = H'*(t*(m x - m z)) := by ring
      _ ≤ _ := h2
  nlinarith [hlin, hsq]

end AcceleratedGN.ModelMonotone
