import AcceleratedGN.Geometry
import AcceleratedGN.Oracle
import LowerSpan
import LongTails.Proofs.GaussNewtonMajorization

/-! Reductions from measurement and linear algebra to the functional model comparisons. -/

namespace AcceleratedGN.Protocols

open Finset Set
open scoped RealInnerProductSpace

/-- On an arbitrary trial domain two global affine supports certify the strong comparison. -/
theorem fenchel_certificate {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Set X} (φ g : X → ℝ) (z b a v : X) {H bφ bg B : ℝ} (hz : z ∈ C)
    (hφ : ∀ w ∈ C, φ z - bφ + ⟪a,w-z⟫ ≤ φ w)
    (hg : ∀ w ∈ C, g z - bg + ⟪v,w-z⟫ ≤ g w)
    (hd : ∀ w ∈ C, ‖w-z‖ ≤ B) :
    Solves C (fun w ↦ φ w + g w + H/2*‖w-b‖^2) H
      (bφ+bg+B*‖a+v+H • (z-b)‖) z := by
  refine ⟨hz,fun w hw ↦ ?_⟩
  have he : w-b=(w-z)+(z-b) := by abel
  have hex := norm_add_sq_real (w-z) (z-b)
  rw [← he, real_inner_comm (z-b) (w-z)] at hex
  have hh := abs_real_inner_le_norm (a+v+H • (z-b)) (w-z)
  have hbound := mul_le_mul_of_nonneg_left (hd w hw) (norm_nonneg (a+v+H • (z-b)))
  have hl := (neg_le_abs ⟪a+v+H • (z-b),w-z⟫).trans (hh.trans hbound)
  simp only [inner_add_left,real_inner_smul_left] at hl
  dsimp only
  rw [hex]
  nlinarith only [hφ w hw, hg w hw, hl]

/-- Regularization increases the norm of the genuine model gradient mapping. -/
theorem mapping_monotone {X : Type*} [NormedAddCommGroup X] {C : Set X}
    (m : X → ℝ) {x u v : X} {H M : ℝ} (hH : 0 < H) (hle : H ≤ M)
    (hu : Solves C (fun z ↦ m z+H/2*‖z-x‖^2) H 0 u)
    (hv : Solves C (fun z ↦ m z+M/2*‖z-x‖^2) M 0 v) :
    H*‖u-x‖ ≤ M*‖v-x‖ := by
  have h₁ := hu.2 v hv.1
  have h₂ := hv.2 u hu.1
  rw [norm_sub_rev v u] at h₁
  have h₃ : |‖u-x‖-‖v-x‖| ≤ ‖u-v‖ := by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u-x) (v-x)
  have hs := sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using h₃ :
      |‖u-x‖-‖v-x‖| ≤ |‖u-v‖|)
  have hprod : (‖u-x‖-‖v-x‖)*(H*‖u-x‖-M*‖v-x‖) ≤ 0 := by
    nlinarith only [h₁,h₂, mul_nonneg (show 0 ≤ H+M by linarith) (sub_nonneg.mpr hs)]
  by_cases h : ‖u-x‖ ≤ ‖v-x‖
  · exact (mul_le_mul_of_nonneg_left h hH.le).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod (sub_pos.mpr (lt_of_not_ge h)))

/-- A compressed or decoded row may be any linear combination of rows of the exact jet. -/
theorem simulated_span {E U V : Type*} [AddCommGroup E] [Module ℝ E]
    (exactRows : ℕ → U → E) (observed : ℕ → V → E) (k : ℕ)
    (hs : ∀ i, ∀ v, observed i v ∈ Submodule.span ℝ (Set.range (exactRows i))) :
    GaussNewton.Lower.seen observed k ≤ GaussNewton.Lower.seen exactRows k := by
  apply Submodule.span_le.mpr
  rintro w ⟨i,hi,v,rfl⟩
  apply (Submodule.span_mono (s := Set.range (exactRows i)) ?_) (hs i v)
  rintro w ⟨a,rfl⟩
  exact ⟨i,hi,a,rfl⟩

theorem corrected_value {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F Fs rs R c : Y)
    (J A : X →L[ℝ] Y) (d : X) {u v e : ℝ} (hs : ‖rs-Fs‖ ≤ u) (hJ : ‖A-J‖ ≤ v)
    (ht : F = Fs+J d+R) (hc : ‖c-R‖ ≤ e) :
    ‖rs + A d + c - F‖ ≤ u+v*‖d‖+e := by
  rw [ht, show rs+A d+c-(Fs+J d+R)=(rs-Fs)+(A-J) d+(c-R) by simp; abel]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add hs (((A-J).le_opNorm d).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg d))))) hc)

theorem correction_scales {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (J : X → X →L[ℝ] Y)
    (s d : X) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) :
    ‖F (s+d)-F s-J s d‖ ≤ L/2*‖d‖^2 ∧ ‖J (s+d)-J s‖ ≤ L*‖d‖ := by
  exact ⟨LongTails.Proofs.GaussNewtonMajorization.taylor_remainder F J hL hF hJ s d,
    by simpa using hJ (s+d) s⟩

/-- Converting an estimated population intercept to a scalar affine root preserves squared risk
up to the exact scale of the known derivative. -/
theorem affine_risk (θ θhat s : ℝ) (hs : s ≠ 0) :
    (θhat/s-θ/s)^2=(θhat-θ)^2/s^2 := by field_simp

end AcceleratedGN.Protocols
