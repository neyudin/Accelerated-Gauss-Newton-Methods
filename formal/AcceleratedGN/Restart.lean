import Mathlib
import AcceleratedGN.Regimes

/-!
# Level-driven restarts with the factor one quarter

A stage of the accelerated method that starts from a point with gap `δ` and runs `k` iterations
satisfies `new (k+1)² ≤ 2 M R²`, where `R` is the distance to the solution set. Under sharp
growth `κ R ≤ δ`. Restarting when the gap has dropped by the factor `q` costs
`√(2/q) / (1 - √q) · √(M δ₀/κ²)` iterations in total, and `q = 1/4` minimizes this factor.

* `quarter_epoch`: a stage of length `k` with `8 M δ ≤ κ² (k+1)²` reduces the gap by four.
* `quarter_stage_sum`: the stage lengths `√(8 M δ_s / κ²)` with `δ_s ≤ 4^{-s} δ₀` sum to at most
  `4 √2 √(M δ₀/κ²)`, against `(4 + 2√2) √(M δ₀/κ²)` for halving.
* `restart_factor_optimal`: `t (1-t) ≤ 1/4`, so `1/(t (1-t)) ≥ 4` for every `t = √q ∈ (0,1)`.
-/

namespace AcceleratedGN.Restart

theorem quarter_epoch {new δ R M κ K : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hK : 0 < K) (hnew : new*K^2 ≤ 2*M*R^2) (hsharp : κ*R ≤ δ) (hlen : 8*M*δ ≤ κ^2*K^2) :
    new ≤ δ/4 := by
  have hκR : (κ*R)^2 ≤ δ^2 := pow_le_pow_left₀ (by positivity) hsharp 2
  have hpos : 0 < K^2*κ^2 := by positivity
  have hA : new*K^2*κ^2 ≤ 2*M*δ^2 := by nlinarith [mul_le_mul_of_nonneg_left hκR hM]
  have hB : 2*M*δ^2 ≤ δ/4*(K^2*κ^2) := by nlinarith [mul_le_mul_of_nonneg_left hlen hδ]
  have : new*(K^2*κ^2) ≤ δ/4*(K^2*κ^2) := by nlinarith
  exact le_of_mul_le_mul_right this hpos

/-- The geometric series `∑ (1/2)^s ≤ 2`. -/
theorem half_sum (S : ℕ) : ∑ s ∈ Finset.range S, (1/2:ℝ)^s ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  have : 0 ≤ (1/2:ℝ)^S := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

theorem quarter_stage_sum (c : ℝ) (hc : 0 ≤ c) (S : ℕ) :
    ∑ s ∈ Finset.range S, Real.sqrt (8*c*(1/4)^s) ≤ 4*Real.sqrt 2*Real.sqrt c := by
  have h8 : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hterm : ∀ s : ℕ, Real.sqrt (8*c*(1/4)^s) = 2*Real.sqrt 2*Real.sqrt c*(1/2)^s := by
    intro s
    have hq : Real.sqrt ((1/4:ℝ)^s) = (1/2)^s := by
      rw [show (1/4:ℝ)^s = ((1/2)^s)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h8, hq]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have := half_sum S
  have hpos : 0 ≤ 2*Real.sqrt 2*Real.sqrt c := by positivity
  nlinarith

/-- One stage suffices once `M δ ≤ κ²/2`. -/
theorem single_step_stage {new δ R M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hnew : new*2^2 ≤ 2*M*R^2) (hsharp : κ*R ≤ δ) (hsmall : M*δ ≤ κ^2/2) : new ≤ δ/4 :=
  quarter_epoch hM hκ hδ hR (by norm_num) hnew hsharp (by nlinarith)

theorem restart_factor_optimal (t : ℝ) : t*(1-t) ≤ 1/4 := by
  nlinarith [sq_nonneg (t - 1/2)]

/-- The halving constant exceeds the quarter constant: `4 √2 < 4 + 2 √2`. -/
theorem quarter_beats_half : 4*Real.sqrt 2 < 4 + 2*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith


/-- The one-step bound under the linearized error bound is nondecreasing in the curvature, so
one bound with the largest accepted curvature `Hb` covers every adaptive step. -/
theorem gamma_curvature_mono {H Hb κ δ : ℝ} (hH : 0 < H) (hHb : H ≤ Hb) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) : AcceleratedGN.Regimes.gamma H κ δ ≤ AcceleratedGN.Regimes.gamma Hb κ δ := by
  unfold AcceleratedGN.Regimes.gamma
  have hHb0 : 0 < Hb := lt_of_lt_of_le hH hHb
  have hκ2 : 0 < κ^2 := by positivity
  simp only [max_eq_left hδ]
  split_ifs with h1 h2 h2
  · -- both above the threshold
    have : κ^2/(2*Hb) ≤ κ^2/(2*H) := by
      apply div_le_div_of_nonneg_left hκ2.le (by positivity) (by linarith)
    linarith
  · exact absurd (le_trans h1 (by nlinarith)) h2
  · -- H below, Hb above the threshold: H δ²/(2κ²) ≤ δ/2 ≤ δ - κ²/(2 Hb)
    push Not at h1
    have hb1 : H*δ^2/(2*κ^2) ≤ δ/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hb2 : δ/2 ≤ δ - κ^2/(2*Hb) := by
      have : κ^2/(2*Hb) ≤ δ/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  · -- both below the threshold
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hHb (sq_nonneg δ)

/-- Leading counts per linearization for known curvature. The sharp lower bound
is evaluated at one seventh of the initial gap, as in the hard family. -/
theorem leading_ratios :
    (2*2/(1/816):ℝ)=3264 ∧ (2*2/(1/51):ℝ)=204 ∧ (2*4/(1/51):ℝ)=408 ∧
    16/Real.sqrt 3 < 93/10 ∧ 8*Real.sqrt 3 < 139/10 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hpos : 0 < Real.sqrt 3 := by positivity
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
  · apply (div_lt_iff₀ hpos).2
    linarith [(sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 160/93) hpos.le).1 (by nlinarith : (160/93:ℝ)^2 < (Real.sqrt 3)^2)]
  · have upper := (sq_lt_sq₀ hpos.le (by norm_num : (0:ℝ) ≤ 139/80)).1
      (by nlinarith : (Real.sqrt 3)^2 < (139/80:ℝ)^2)
    linarith

end AcceleratedGN.Restart
