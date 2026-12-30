import AcceleratedGN.Models
import AcceleratedGN.Transfer
import LongTails.Proofs.GaussNewtonDualInverse

/-! Fixed-curvature inexact steps, including perturbation of a surjective Jacobian. -/

namespace AcceleratedGN.FixedOracle

open Set

variable {E V : Type*} [NormedAddCommGroup E]

theorem young (q s : ℝ) {L : ℝ} (hL : 0 < L) :
    q*s ≤ L/2*s^2 + q^2/(2*L) := by
  apply (mul_le_mul_iff_of_pos_right hL).mp
  field_simp
  nlinarith [sq_nonneg (q-L*s)]

/-- The comparator is an arbitrary feasible point; only measured subproblem optimality is used. -/
theorem upper_model {C : Set E} (f m mh : E → ℝ) {u z : E} {L p q : ℝ}
    (hL : 0 < L) (hz : z ∈ C) (htrue : f z ≤ m z + L/2*‖z-u‖^2)
    (herr : ∀ x ∈ C, |mh x - m x| ≤ p + q*‖x-u‖)
    (hmin : IsMinOn (fun x ↦ mh x + L*‖x-u‖^2) C z) (w : E) (hw : w ∈ C) :
    f z ≤ mh w + L*‖w-u‖^2 + p + q^2/(2*L) ∧
    f z ≤ m w + L*‖w-u‖^2 + q*‖w-u‖ + 2*p + q^2/(2*L) := by
  have hopt := hmin hw
  change mh z + L*‖z-u‖^2 ≤ mh w + L*‖w-u‖^2 at hopt
  have h1 := (abs_le.mp (herr z hz)).1
  have h2 := (abs_le.mp (herr w hw)).2
  have h3 := young q ‖z-u‖ hL
  constructor <;> linarith

theorem descent {fz fu mT t L p q D : ℝ} (hL : 0 < L)
    (h : fz ≤ mT + L*t^2 + q*t + 2*p + q^2/(2*L))
    (hT : mT + L*t^2 = fu-D) (hgrowth : L*t^2 ≤ D) :
    fz ≤ fu - D/2 + 2*p + q^2/L := by
  have hy := young q t hL
  rw [show q^2/L = 2*(q^2/(2*L)) by ring]
  linarith

/-- A minimum over actual iterates. The two measured comparisons cost at most four value radii. -/
theorem stationarity (f D G : ℕ → ℝ) {L p q fstar : ℝ} (hL : 0 < L)
    (hfloor : ∀ i, fstar ≤ f i)
    (hstep : ∀ i, f (i+1) ≤ f i - D i/2 + 6*p + q^2/L)
    (hmap : ∀ i, G i ^ 2 ≤ 4*L*D i) {N : ℕ} (hN : 0 < N) :
    ∃ i < N, G i ^ 2 ≤ 8*L*(f 0-fstar)/N + 48*L*p + 8*q^2 := by
  obtain ⟨i, hi, hd⟩ := AcceleratedGN.Transfer.min_decrease_le f
    (fun i ↦ D i/2-6*p-q^2/L) hfloor (fun j ↦ by linarith [hstep j]) N hN
  refine ⟨i,hi,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 8*L)
  have hcancel : 8*L*(q^2/L) = 8*q^2 := by field_simp
  have hres : 8*L*((f 0-fstar)/(N:ℝ)) = 8*L*(f 0-fstar)/N := by ring
  nlinarith only [hmap i,h1,hcancel,hres]

theorem error_bound {fz fstar fu t L p q k d mw : ℝ}
    (_hk : 0 < k) (hL : 0 ≤ L) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hlen : d ≤ t*(fu-fstar)/k) (hm : mw ≤ (1-t)*fu+t*fstar)
    (h : fz ≤ mw + L*d^2 + q*d + 2*p + q^2/(2*L)) :
    fz-fstar ≤ (1-t+t*q/k)*(fu-fstar) + L*t^2/k^2*(fu-fstar)^2 + 2*p + q^2/(2*L) := by
  have h1 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hd (hd.trans hlen)).2 hlen) hL
  have h2 := mul_le_mul_of_nonneg_left hlen hq
  calc
    _ ≤ (1-t)*fu+t*fstar-fstar+L*(t*(fu-fstar)/k)^2+q*(t*(fu-fstar)/k)+2*p+q^2/(2*L) := by linarith
    _ = _ := by ring

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The lower singular-value bound is on the adjoint, so the result applies to wide systems. -/
theorem perturbed_preimage (A B : X →L[ℝ] Y) (b : Y) {k q : ℝ}
    (hq : q < k) (hA : ∀ y, k*‖y‖ ≤ ‖A.adjoint y‖) (hd : ‖B-A‖ ≤ q) :
    ∃ w, b+B w=0 ∧ ‖w‖ ≤ ‖b‖/(k-q) := by
  have hB (y : Y) : (k-q)*‖y‖ ≤ ‖B.adjoint y‖ := by
    have he : ‖B.adjoint y - A.adjoint y‖ ≤ q*‖y‖ := by
      have h := ((B-A).adjoint).le_opNorm y
      simpa only [map_sub, sub_apply, LinearIsometryEquiv.norm_map] using
        h.trans (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map (B-A)).le.trans hd)
          (norm_nonneg y))
    linarith [norm_sub_norm_le (A.adjoint y) (B.adjoint y), norm_sub_rev (A.adjoint y) (B.adjoint y), hA y]
  obtain ⟨w, hw, hw'⟩ := LongTails.Proofs.GaussNewtonDualInverse.dual_preimage B (sub_pos.mpr hq) hB (-b)
  exact ⟨w, by simp [hw], by simpa using hw'⟩

/-- Step length and true objective from the perturbed linearization, including the zero-residual case. -/
theorem nondegenerate_step (A B : X →L[ℝ] Y) (r b : Y) (d : X) (φ : Y → ℝ)
    {fz k L H p q : ℝ} (hH : 0 < H) (hHL : L ≤ H) (hq : q < k)
    (hA : ∀ y, k*‖y‖ ≤ ‖A.adjoint y‖) (hd : ‖B-A‖ ≤ q) (hb : ‖b-r‖ ≤ p)
    (hn : ∀ y, 0 ≤ φ y) (h0 : φ 0=0) (hlip : ∀ a b, |φ a-φ b| ≤ ‖a-b‖)
    (hm : ∀ w, φ (b+B d) + H/2*‖d‖^2 ≤ φ (b+B w) + H/2*‖w‖^2)
    (htrue : fz ≤ φ (r+A d) + L/2*‖d‖^2) :
    ‖d‖ ≤ (‖r‖+p)/(k-q) ∧
    fz ≤ p+q*((‖r‖+p)/(k-q)) + H/2*((‖r‖+p)/(k-q))^2 := by
  obtain ⟨w, hw, hlen⟩ := perturbed_preimage A B b hq hA hd
  have hcmp := hm w
  rw [hw, h0, zero_add] at hcmp
  have hrad : ‖w‖ ≤ (‖r‖+p)/(k-q) := hlen.trans (div_le_div_of_nonneg_right
    (by linarith [norm_sub_norm_le b r]) (sub_pos.mpr hq).le)
  have hs : ‖d‖ ≤ ‖w‖ := by
    by_contra! h
    have hp := mul_pos hH (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg w) (norm_nonneg d)).2 h))
    nlinarith [hn (b+B d)]
  have herr := (abs_le.mp (by simpa using
    AcceleratedGN.affine_error φ r b A B d zero_le_one (by simpa using hlip) hb hd)).1
  have hsq := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg w) ((norm_nonneg w).trans hrad)).2 hrad) hH.le
  have hlin := mul_le_mul_of_nonneg_left (hs.trans hrad) ((norm_nonneg _).trans hd)
  exact ⟨hs.trans hrad, by nlinarith [mul_nonneg (sub_nonneg.mpr hHL) (sq_nonneg ‖d‖)]⟩

end Hilbert

end AcceleratedGN.FixedOracle
