import AcceleratedGN.Inexact
import AcceleratedGN.Regimes

/-! The normalized sketch-and-solve model, its curvature test, and the residual floor. -/

namespace AcceleratedGN.SketchStep

theorem distortion {η x sx : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ sx) (hη : 0 ≤ η) (hη1 : η < 1)
    (lo : (1-η)*x^2 ≤ sx^2) (hi : sx^2 ≤ (1+η)*x^2) :
    Real.sqrt (1-η)*x ≤ sx ∧ sx ≤ Real.sqrt (1+η)*x := by
  constructor
  · simpa [Real.sqrt_mul (sub_nonneg.mpr hη1.le),Real.sqrt_sq hx,Real.sqrt_sq hs] using Real.sqrt_le_sqrt lo
  · simpa [Real.sqrt_mul (show 0 ≤ 1+η by linarith),Real.sqrt_sq hx,Real.sqrt_sq hs] using Real.sqrt_le_sqrt hi

/-- Normalizing by the observed intercept preserves both comparisons, including zero
trial residuals. Here a and b are the lower and upper norm distortion factors. -/
theorem normalized {a b r sr v sv : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) (hv : 0 ≤ v)
    (lr : a*r ≤ sr) (ur : sr ≤ b*r) (lv : a*v ≤ sv) (uv : sv ≤ b*v) :
    v ≤ (b/a)*(r/sr*sv) ∧ r/sr*sv ≤ (b/a)*v := by
  have hsr := (mul_pos ha hr).trans_le lr
  have hb := ha.trans_le hab
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right ur (mul_nonneg ha.le hv)
    have h₂ := mul_le_mul_of_nonneg_left lv (mul_nonneg hb.le hr.le)
    field_simp [ha,hsr]
    linarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_right lr (mul_nonneg hb.le hv)
    have h₂ := mul_le_mul_of_nonneg_left uv (mul_nonneg ha.le hr.le)
    field_simp [ha,hsr]
    linarith only [h₁,h₂]

theorem factor {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) :
    1 ≤ Real.sqrt (1+η)/Real.sqrt (1-η) ∧
    (Real.sqrt (1+η)/Real.sqrt (1-η))^2=(1+η)/(1-η) := by
  constructor
  · apply (one_le_div (Real.sqrt_pos.mpr (sub_pos.mpr hη1))).2
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [div_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]

theorem accepts {f m approx c L H θ d : ℝ} (upper : f ≤ m+L/2*d^2)
    (distort : m ≤ c*approx) (curvature : L ≤ (1-θ)*H) :
    f ≤ approx+(1-θ)*H/2*d^2+(c-1)*approx := by
  linarith only [upper,distort,mul_le_mul_of_nonneg_right curvature (sq_nonneg d)]

theorem compare {X : Type*} (m approx dist : X → ℝ) {z : X} {f c H B θ : ℝ}
    (hθ : 0 ≤ θ) (hc : 1 ≤ c) (hH : 0 ≤ H) (hB : H ≤ B)
    (accept : f ≤ approx z+(1-θ)*H/2*(dist z)^2+(c-1)*approx z)
    (opt : ∀ w, approx z+H/2*(dist z)^2 ≤ approx w+H/2*(dist w)^2)
    (distort : ∀ w, approx w ≤ c*m w) (w : X) :
    f ≤ c^2*(m w+B/2*(dist w)^2) := by
  have hc0 : 0 ≤ c := by linarith
  have hB0 := hH.trans hB
  have hz : 0 ≤ H*(dist z)^2 := mul_nonneg hH (sq_nonneg _)
  have hw : 0 ≤ B*(dist w)^2 := mul_nonneg hB0 (sq_nonneg _)
  have hscale := mul_le_mul_of_nonneg_right hB (sq_nonneg (dist w))
  have hscale' := mul_le_mul_of_nonneg_left hscale hc0
  have hsq : c ≤ c^2 := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc)]
  linarith only [accept,mul_nonneg hθ hz,mul_nonneg (sub_nonneg.mpr hc) hz,
    mul_le_mul_of_nonneg_left (opt w) hc0,mul_le_mul_of_nonneg_left (distort w) hc0,
    hscale',mul_le_mul_of_nonneg_right hsq hw]

theorem pl_floor (g : ℕ → ℝ) {η lam fstar : ℝ} (hη : 0 ≤ η) (hη1 : η < 1)
    (hlam : lam ≤ 1) (contract : 2*η < (1+η)*lam) (hf : 0 ≤ fstar)
    (step : ∀ k, g (k+1)+fstar ≤ (1+η)/(1-η)*((1-lam)*g k+fstar)) (N : ℕ) :
    g N ≤ ((1+η)/(1-η)*(1-lam))^N*g 0+2*η*fstar/((1+η)*lam-2*η) := by
  let c := (1+η)/(1-η)
  have hd := sub_pos.mpr hη1
  have hc : 1 ≤ c := (one_le_div hd).2 (by linarith)
  have hr : c*(1-lam)<1 := by
    dsimp [c]; rw [div_mul_eq_mul_div,div_lt_one hd]; linarith
  have hh := AcceleratedGN.Inexact.geometric_floor g (mul_nonneg (by linarith : 0 ≤ c) (sub_nonneg.mpr hlam))
    hr (mul_nonneg (sub_nonneg.mpr hc) hf) (fun k ↦ by
      have h := step k; change g (k+1)+fstar ≤ c*((1-lam)*g k+fstar) at h; linarith) N
  have eq : (c-1)*fstar/(1-c*(1-lam))=2*η*fstar/((1+η)*lam-2*η) := by
    apply (div_eq_div_iff (sub_pos.mpr hr).ne' (sub_pos.mpr contract).ne').2
    dsimp [c]; field_simp; ring
  rwa [eq] at hh

/-- The condition for the sketched LEB recurrence is written without division by η,
so it also covers the undistorted sketch. In the far branch the scaled initial-gap
condition suffices, and the local branch retains the quadratic recurrence. -/
theorem root_regimes {η H κ s : ℝ} (hη : 0 ≤ η) (hη3 : η ≤ 1/3) (hH : 0 < H)
    (hk : 0 < κ) (hs : 0 ≤ s) (cap : 4*η*H*s ≤ (1+η)*κ^2) :
    (1+η)/(1-η)*Regimes.gamma H κ s ≤ s ∧
    (H*s < κ^2 → (1+η)/(1-η)*Regimes.gamma H κ s=(1+η)/(1-η)*H*s^2/(2*κ^2)) := by
  have hd : 0 < 1-η := by linarith
  have hκ : 0 < 2*κ^2 := by positivity
  have hh : 0 < 2*H := by positivity
  unfold Regimes.gamma
  rw [max_eq_left hs]
  split_ifs with high
  · refine ⟨?_,fun h ↦ (not_lt_of_ge high h).elim⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    have hp := mul_le_mul_of_nonneg_right cap (by norm_num : (0:ℝ) ≤ 1/2)
    apply (mul_le_mul_iff_of_pos_right hh).mp
    field_simp
    linarith only [hp]
  · refine ⟨?_,fun _ ↦ by ring⟩
    have e : (1+η)/(1-η)*(H*s^2/(2*κ^2)) = (1+η)*(H*s^2)/((1-η)*(2*κ^2)) := div_mul_div_comm ..
    rw [e,div_le_iff₀ (mul_pos hd hκ)]
    have localBound := mul_le_mul_of_nonneg_right (le_of_not_ge high) (mul_nonneg (show 0 ≤ 1+η by linarith) hs)
    have fac := mul_le_mul_of_nonneg_right (show 1+η ≤ 2*(1-η) by linarith) (mul_nonneg (sq_nonneg κ) hs)
    linarith only [localBound,fac]

end AcceleratedGN.SketchStep
