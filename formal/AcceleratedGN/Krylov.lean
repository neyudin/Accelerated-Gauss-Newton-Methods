import Mathlib

/-! The exact-arithmetic Krylov minimization property of LSQR, in singular-vector
coordinates. The normal spectrum is scaled to [1,c²]. -/

namespace AcceleratedGN.Krylov

open Polynomial Real Finset

theorem preconditioner {j sj ridge w η : ℝ} (hr : 0 ≤ ridge) (he : 0 ≤ η) (he1 : η < 1)
    (hl : (1-η)*j ≤ sj) (hu : sj ≤ (1+η)*j) (hp : sj+ridge=w) :
    w/(1+η) ≤ j+ridge ∧ j+ridge ≤ w/(1-η) := by
  constructor
  · apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg hr he]
  · apply (le_div_iff₀ (by linarith)).2
    nlinarith [mul_nonneg hr he]

theorem chebyshev_certificate (k : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0=1 ∧ ∀ x ∈ Set.Icc 1 (c^2),
      |p.eval x| ≤ 2*((c-1)/(c+1))^k := by
  classical
  let q := (c+1)/(c-1)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hd : 0 < c^2-1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hc)]
  let t := Chebyshev.T ℝ (k:ℤ)
  let a : ℝ[X] := C ((c^2+1)/(c^2-1)) - C (2/(c^2-1))*X
  have hcosh : cosh (log q)=(c^2+1)/(c^2-1) := by
    rw [cosh_eq,exp_log hq,exp_neg,exp_log hq]
    dsimp [q]; field_simp [show c-1 ≠ 0 by linarith,show c+1 ≠ 0 by linarith]; ring
  let D := t.eval ((c^2+1)/(c^2-1))
  have hD : D=(q^k+(q^k)⁻¹)/2 := by
    dsimp [D,t]; rw [← hcosh,Chebyshev.T_real_cosh,cosh_eq,exp_neg]
    simp [Real.exp_nat_mul,Real.exp_log hq]
  have hD0 : 0 < D := by rw [hD]; positivity
  let p := C D⁻¹ * t.comp a
  refine ⟨p,?_,?_,?_⟩
  · have ha : a.natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp))
    have hcomp := natDegree_comp_le (p := t) (q := a)
    have hdeg : t.natDegree=k := by simp [t,Chebyshev.natDegree_T]
    exact (natDegree_C_mul_le ..).trans (hcomp.trans (by rw [hdeg]; simpa using Nat.mul_le_mul_left k ha))
  · simp [p,a,D,hD0.ne', Polynomial.eval_comp]
  · intro x hx
    let v := (c^2+1)/(c^2-1)-2/(c^2-1)*x
    have hev : a.eval x=v := by simp [a,v]
    have hv : v ∈ Set.Icc (-1:ℝ) 1 := by
      have h : v=(c^2+1-2*x)/(c^2-1) := by dsimp [v]; ring
      rw [h]
      exact ⟨(le_div_iff₀ hd).2 (by linarith [hx.2]),(div_le_iff₀ hd).2 (by linarith [hx.1])⟩
    have hab : |t.eval v| ≤ 1 := by
      rw [← Real.cos_arccos hv.1 hv.2,Chebyshev.T_real_cos]
      exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have hinv : D⁻¹ ≤ 2*(q^k)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hD0]
      have h : q^k ≤ 2*D := by rw [hD]; linarith [inv_nonneg.mpr (pow_pos hq k).le]
      have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_pos hq k).le)
      rw [inv_mul_cancel₀ (pow_pos hq k).ne'] at h'
      linarith
    have hqinv : q⁻¹=(c-1)/(c+1) := by dsimp [q]; rw [inv_div]
    simp only [p,eval_mul,eval_C,eval_comp,hev,abs_mul,abs_of_pos (inv_pos.mpr hD0)]
    calc
      D⁻¹*|t.eval v| ≤ D⁻¹*1 := mul_le_mul_of_nonneg_left hab (inv_pos.mpr hD0).le
      _ ≤ _ := by simpa [← inv_pow,hqinv] using hinv

/-- The attainable normal-equation residual polynomials have constant term one.
Writing p=1-Xq gives the Krylov correction of degree strictly less than k. -/
theorem residual_polynomial {p : ℝ[X]} {k : ℕ} (hk : 0 < k) (hdeg : p.natDegree ≤ k)
    (hp : p.eval 0=1) :
    ∃ q : ℝ[X], q.natDegree < k ∧ ∀ x, p.eval x=1-x*q.eval x := by
  let r := 1-p
  have hr : r.natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le (by simp) hdeg)
  have hc : r.coeff 0=0 := by simpa [r,coeff_zero_eq_eval_zero] using sub_eq_zero.mpr hp.symm
  refine ⟨r.divX,by rw [natDegree_divX_eq_natDegree_tsub_one]; omega,?_⟩
  intro x
  have h := congrArg (Polynomial.eval x) (X_mul_divX_add r)
  simp [hc,r] at h
  linarith

/-- Variational LSQR in the diagonal coordinates of the normal operator. If e_i is the
initial energy in eigendirection i, a polynomial correction q yields energy
Σ e_i (1-λ_i q(λ_i))². The Krylov minimizer attains at most this value for every q. -/
theorem lsqr_gap {ι : Type*} [Fintype ι] (eig e : ι → ℝ) {c gap rhs : ℝ} (hc : 1 < c)
    (hs : ∀ i, eig i ∈ Set.Icc 1 (c^2)) (he : ∀ i, 0 ≤ e i)
    (hproj : ∑ i, e i ≤ rhs^2) {k : ℕ} (hk : 0 < k)
    (hmin : ∀ q : ℝ[X], q.natDegree < k → gap ≤ ∑ i, e i*(1-eig i*q.eval (eig i))^2) :
    gap ≤ 4*((c-1)/(c+1))^(2*k)*rhs^2 := by
  obtain ⟨p,hdeg,hp,hbound⟩ := chebyshev_certificate k hc
  obtain ⟨q,hq,heq⟩ := residual_polynomial hk hdeg hp
  let b := 2*((c-1)/(c+1))^k
  have hsum : ∑ i, e i*(1-eig i*q.eval (eig i))^2 ≤ ∑ i, e i*b^2 := by
    apply Finset.sum_le_sum
    intro i _
    have h := hbound (eig i) (hs i)
    rw [← heq]
    apply mul_le_mul_of_nonneg_left _ (he i)
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).2 h
  rw [← Finset.sum_mul] at hsum
  have h := (hmin q hq).trans (hsum.trans (mul_le_mul_of_nonneg_right hproj (sq_nonneg b)))
  dsimp [b] at h
  convert h using 1; ring

/-- Includes the initial iterate and a perfectly conditioned preconditioner. -/
theorem lsqr_all {ι : Type*} [Fintype ι] (eig e : ι → ℝ) {c gap rhs : ℝ} (hc : 1 ≤ c)
    (hs : ∀ i, eig i ∈ Set.Icc 1 (c^2)) (he : ∀ i, 0 ≤ e i)
    (hproj : ∑ i, e i ≤ rhs^2) (k : ℕ) (hinitial : gap ≤ ∑ i, e i)
    (hmin : ∀ q : ℝ[X], q.natDegree < k → gap ≤ ∑ i, e i*(1-eig i*q.eval (eig i))^2) :
    gap ≤ 4*((c-1)/(c+1))^(2*k)*rhs^2 := by
  rcases k with _ | k
  · simp only [mul_zero,pow_zero,mul_one]
    linarith [hinitial.trans hproj,sq_nonneg rhs]
  rcases eq_or_lt_of_le hc with h | h
  · subst c
    have h1 (i : ι) : eig i=1 := by simpa using hs i
    have H := hmin 1 (by simp)
    simpa [h1] using H
  · exact lsqr_gap eig e h hs he hproj (Nat.succ_pos k) hmin

end AcceleratedGN.Krylov
