import AcceleratedGN.Rates
import AcceleratedGN.Oracle

/-! Stationarity floors, selecting a saved iterate and the price of the Taylor snapshot. -/

namespace AcceleratedGN.Precision

open Set Finset

/-- The scalar regularized least-absolute-residual step.  Coordinates are translated to
the root, and symmetry allows the displayed nonnegative input displacement. -/
theorem scalar_prox {d s M : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hM : 0 < M) :
    let z := max 0 (d-s/M)
    (∀ w : ℝ, s*|z|+M/2*(z-d)^2 ≤ s*|w|+M/2*(w-d)^2-M/2*(w-z)^2) ∧
    M*|z-d|=min s (M*d) := by
  dsimp only
  by_cases h : s/M ≤ d
  · rw [max_eq_right (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
    have hs' : 0 ≤ s/M := div_nonneg hs hM.le
    constructor
    · intro w
      have h' := mul_le_mul_of_nonneg_left (le_abs_self w) hs
      field_simp
      nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr h')]
    · rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hs',min_eq_left]
      · field_simp
      · nlinarith [(div_le_iff₀ hM).mp h]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left (sub_nonpos.mpr h'),abs_zero]
    constructor
    · intro w
      have hm : M*d ≤ s := by nlinarith [(le_div_iff₀ hM).mp h']
      have hb := (mul_le_mul_of_nonneg_left (le_abs_self w) (mul_nonneg hM.le hd)).trans
        (mul_le_mul_of_nonneg_right hm (abs_nonneg w))
      nlinarith
    · rw [zero_sub,abs_neg,abs_of_nonneg hd,min_eq_right]
      nlinarith [(le_div_iff₀ hM).mp h']

theorem saved_model_distance {s t e p q M : ℝ} (ht : 0 ≤ t)
    (hM : 0 < M) (htri : t ≤ s+e) (hmodel : M*e^2 ≤ 2*p+q*(2*s+e)) :
    M^2*t^2 ≤ 4*M^2*s^2+8*M*p+10*q^2 := by
  have ht' := pow_le_pow_left₀ ht htri 2
  have hm := mul_le_mul_of_nonneg_left hmodel hM.le
  nlinarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg M), hm, sq_nonneg (M*e-q),
    sq_nonneg (M*s-2*q), sq_nonneg (M*(s-e))]

theorem saved_selection {ι : Type*} (trueSquared measuredSquared : ι → ℝ) (selected : ι)
    {p q M : ℝ} (hm : ∀ j, measuredSquared selected ≤ measuredSquared j)
    (h₁ : ∀ j, trueSquared j ≤ 4*measuredSquared j+8*M*p+10*q^2)
    (h₂ : ∀ j, measuredSquared j ≤ 4*trueSquared j+8*M*p+10*q^2) (j : ι) :
    trueSquared selected ≤ 16*trueSquared j+40*M*p+50*q^2 := by
  linarith [h₁ selected,h₂ j,hm j]

/-- Conditional raw moments of the age of a snapshot, refreshed at the initial base.
Probability q of retaining the anchor sends age A to A+1 and otherwise resets it to zero. -/
noncomputable def ageMoment (q : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j=0 then 1 else 0
  | n+1, j => if j=0 then 1 else q * ∑ i ∈ range (j+1), (j.choose i : ℝ)*ageMoment q n i

theorem age_bounds {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ageMoment q n 1 ≤ q/(1-q) ∧
    ageMoment q n 2 ≤ q*(1+q)/(1-q)^2 ∧
    ageMoment q n 3 ≤ q*(1+4*q+q^2)/(1-q)^3 ∧
    ageMoment q n 4 ≤ q*(1+11*q+11*q^2+q^3)/(1-q)^4 := by
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have hz (k : ℕ) : ageMoment q k 0=1 := by cases k <;> simp [ageMoment]
  induction n with
  | zero =>
    simp only [ageMoment, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  | succ k ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    let A := q/(1-q)
    let B := q*(1+q)/(1-q)^2
    let C := q*(1+4*q+q^2)/(1-q)^3
    let D := q*(1+11*q+11*q^2+q^3)/(1-q)^4
    have e₁ : q*(1+A)=A := by dsimp [A]; field_simp; ring
    have e₂ : q*(1+2*A+B)=B := by dsimp [A,B]; field_simp; ring
    have e₃ : q*(1+3*A+3*B+C)=C := by dsimp [A,B,C]; field_simp; ring
    have e₄ : q*(1+4*A+6*B+4*C+D)=D := by dsimp [A,B,C,D]; field_simp; ring
    have e (j : ℕ) (h : j≠0) : ageMoment q (k+1) j =
        q * ∑ i ∈ range (j+1), (j.choose i : ℝ)*ageMoment q k i := by simp [ageMoment,h]
    rw [e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)]
    norm_num [Finset.sum_range_succ,Nat.choose,hz]
    change _ ≤ A ∧ _ ≤ B ∧ _ ≤ C ∧ _ ≤ D
    change _ ≤ A at ha
    change _ ≤ B at hb
    change _ ≤ C at hc
    change _ ≤ D at hd
    have h₁ := mul_le_mul_of_nonneg_left ha hq
    have h₂ := mul_le_mul_of_nonneg_left hb hq
    have h₃ := mul_le_mul_of_nonneg_left hc hq
    have h₄ := mul_le_mul_of_nonneg_left hd hq
    constructor
    · linarith only [h₁,e₁]
    refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,e₂,e₃,e₄]

/-- At the ordinary step for 1+x+L*x²/2 the sufficient curvature threshold is attained. -/
theorem quadratic_validation {H L : ℝ} (hH : 1 ≤ H) (hL : 0 ≤ L) :
    |1-1/H+L/(2*H^2)| ≤ |1-1/H| + H/4*(1/H)^2 ↔ 2*L ≤ H := by
  have hp : 0 < H := by linarith
  have hlin : 0 ≤ 1-1/H := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  rw [abs_of_nonneg (add_nonneg hlin (div_nonneg hL (by positivity))),abs_of_nonneg hlin]
  field_simp
  constructor <;> intro h <;> nlinarith

/-- Along the affine line (x,1), the Euclidean norm is one-Lipschitz in x, also
when the optimum residual is positive. -/
theorem line_lipschitz (a b : ℝ) :
    |Real.sqrt (a^2+1)-Real.sqrt (b^2+1)| ≤ |a-b| := by
  let v := fun t : ℝ ↦ (WithLp.toLp 2 ![t,1] : EuclideanSpace ℝ (Fin 2))
  have hn (t : ℝ) : ‖v t‖=Real.sqrt (t^2+1) := by
    rw [← Real.sqrt_sq (norm_nonneg (v t)),EuclideanSpace.real_norm_sq_eq]
    simp [v,Fin.sum_univ_two]
  have hd : ‖v a-v b‖=|a-b| := by
    rw [← Real.sqrt_sq (norm_nonneg (v a-v b)),EuclideanSpace.real_norm_sq_eq]
    simp [v,Fin.sum_univ_two,Real.sqrt_sq_eq_abs]
  rw [← hn,← hn,← hd]
  exact abs_norm_sub_norm_le _ _

theorem relative_floors {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (x : ℝ) :
    η ≤ max ((|x-η|+1)-1) ((|x+η|+1)-1) ∧
    η^2/(1+Real.sqrt 2) ≤ Real.sqrt (1+η^2)-1 ∧
    Real.sqrt (1+η^2)-1 ≤ max (Real.sqrt ((x-η)^2+1)-1) (Real.sqrt ((x+η)^2+1)-1) := by
  have sep := AcceleratedGN.separated_roots x η
  have hs := Real.sq_sqrt (show 0 ≤ 1+η^2 by positivity)
  have upper : Real.sqrt (1+η^2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η,mul_nonneg hη (sub_nonneg.mpr hη1)])
  have low : 1 ≤ Real.sqrt (1+η^2) := by
    simpa using (Real.sqrt_le_sqrt (show 1 ≤ 1+η^2 by nlinarith))
  refine ⟨by simpa using sep,?_,?_⟩
  · apply (div_le_iff₀ (show 0 < 1+Real.sqrt 2 by positivity)).2
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr upper)]
  · have mono (a : ℝ) (ha : η ≤ |a|) : Real.sqrt (1+η^2)-1 ≤ Real.sqrt (a^2+1)-1 := by
      apply sub_le_sub_right
      apply Real.sqrt_le_sqrt
      have h := (sq_le_sq₀ hη (abs_nonneg a)).2 ha
      rw [sq_abs] at h; linarith
    rcases le_max_iff.mp sep with h | h
    · exact (mono _ h).trans (le_max_left _ _)
    · exact (mono _ h).trans (le_max_right _ _)

end AcceleratedGN.Precision
