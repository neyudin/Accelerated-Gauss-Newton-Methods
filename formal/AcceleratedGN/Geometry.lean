import AcceleratedGN.Iteration

/-! Strong convexity of the charged model, the curvature defect and the accelerated sum. -/

namespace AcceleratedGN

open Set
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem centered_square (v x z : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ‖a • x+b • z-v‖^2 = a*‖x-v‖^2+b*‖z-v‖^2-a*b*‖x-z‖^2 := by
  have hv : a • x+b • z-v = a • (x-v)+b • (z-v) := by
    rw [show b=1-a by linarith]
    module
  have hd : x-z=(x-v)-(z-v) := by abel
  rw [hv,hd,norm_add_sq_real,norm_sub_sq_real (x-v) (z-v),norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  have hb' : b=1-a := by linarith
  rw [hb']
  ring

theorem regularized_strong {C : Set X} (m : X → ℝ) (v : X) (H : ℝ) (hm : ConvexOn ℝ C m) :
    StrongConvexOn C H (fun w ↦ m w + H/2*‖w-v‖^2) := by
  refine ⟨hm.1, fun x hx z hz a b ha hb hab ↦ ?_⟩
  have h := hm.2 hx hz ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [centered_square v x z ha hb hab]
  linarith

omit [InnerProductSpace ℝ X] in
theorem prox_drop {C : Set X} (m : X → ℝ) {x T : X} {M : ℝ} (hx : x ∈ C)
    (hs : Solves C (fun w ↦ m w+M/2*‖w-x‖^2) M 0 T) :
    M/2*‖T-x‖^2 ≤ m x - m T - M/2*‖T-x‖^2 := by
  have h := hs.2 x hx
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero,norm_sub_rev x T] at h
  linarith

theorem convex_chord_from_pair {C : Set X} (Φ : X → ℝ) (m : X → X → ℝ)
    (hm : ∀ y ∈ C, ConvexOn ℝ C (m y)) (hexact : ∀ y ∈ C, m y y = Φ y)
    {r a : ℝ} (hr : ∀ y ∈ C, ∀ z ∈ C, m y z ≤ Φ z + r/2*‖z-y‖^2)
    {x z : X} (hx : x ∈ C) (hz : z ∈ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Φ (blend a x z) ≤ (1-a)*Φ x+a*Φ z + r/2*a*(1-a)*‖x-z‖^2 := by
  let y := blend a x z
  have hy : y ∈ C := (hm x hx).1 hx hz (sub_nonneg.mpr ha1) ha (by ring)
  have hc := (hm y hy).2 hx hz (sub_nonneg.mpr ha1) ha (show 1-a+a=1 by ring)
  change m y y ≤ (1-a)*m y x + a*m y z at hc
  rw [hexact y hy] at hc
  have h₁ := mul_le_mul_of_nonneg_left (hr y hy x hx) (sub_nonneg.mpr ha1)
  have h₂ := mul_le_mul_of_nonneg_left (hr y hy z hz) ha
  have ds₁ : x-y = a • (x-z) := by dsimp [y,blend]; module
  have ds₂ : z-y = (1-a) • (z-x) := by dsimp [y,blend]; module
  rw [ds₁,norm_smul,Real.norm_of_nonneg ha] at h₁
  rw [ds₂,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha1),norm_sub_rev z x] at h₂
  nlinarith only [hc,h₁,h₂]

/-- The complete weighted recurrence, with nonconstant momentum curvature. Index zero
denotes the input and weight k is the inverse squared interpolation for step k+1. -/
theorem accelerated_rate (gap radius M error : ℕ → ℝ) (hg : ∀ k, 0 ≤ gap k)
    (hr : ∀ k, 0 ≤ radius k) (hM : ∀ k, 0 < M k) (hmono : Monotone M)
    (hfirst : gap 1 + M 0/2*radius 1 ≤ M 0/2*radius 0 + error 0)
    (hstep : ∀ k, weight (k+1)*gap (k+2) + M (k+1)/2*radius (k+2) ≤
      ((1-2/((k:ℝ)+3))*weight (k+1))*gap (k+1) + M (k+1)/2*radius (k+1) +
        weight (k+1)*error (k+1)) (N : ℕ) :
    weight N*gap (N+1)/M N ≤ radius 0/2 +
      ∑ k ∈ Finset.range (N+1), weight k*error k/M k := by
  have main (n : ℕ) : weight n*gap (n+1)/M n+radius (n+1)/2 ≤ radius 0/2+
      ∑ k ∈ Finset.range (n+1), weight k*error k/M k := by
    induction n with
    | zero =>
      have hw : weight 0 = 1 := by norm_num [weight]
      rw [hw,one_mul,Finset.sum_range_one,hw,one_mul]
      have hn := (hM 0).ne'
      have hh := div_le_div_of_nonneg_right hfirst (hM 0).le
      rw [add_div,add_div,
        show M 0/2*radius 1/M 0=radius 1/2 by field_simp [hn],
        show M 0/2*radius 0/M 0=radius 0/2 by field_simp [hn]] at hh
      linarith
    | succ k ih =>
      have hc : 0 ≤ (1-2/((k:ℝ)+3))*weight (k+1) := by
        apply mul_nonneg _ (by dsimp [weight]; positivity)
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (by positivity)).mpr
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hh := normalize_step (hM (k+1)) (hM k) (hmono (Nat.le_succ k)) (hg (k+1)) hc
        (hstep k)
      have hw := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (weight_step k) (hg (k+1))) (hM k).le
      rw [Finset.sum_range_succ]
      linarith
  linarith [main N, hr (N+1)]

end AcceleratedGN
