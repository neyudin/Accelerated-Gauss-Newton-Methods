import AcceleratedGN.Momentum
import Mathlib

/-! The ordinary and auxiliary comparisons on the actual affine models of a composite problem. -/

namespace AcceleratedGN

open Set
open scoped Topology

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def blend (a : ℝ) (x v : X) : X := (1-a) • x + a • v

theorem blend_difference (a : ℝ) (x v w : X) :
    blend a x w - blend a x v = a • (w-v) := by simp [blend, smul_sub]

/-- The operational specification for a solve on the feasible domain. -/
def Solves (C : Set X) (Q : X → ℝ) (H ξ : ℝ) (z : X) : Prop :=
  z ∈ C ∧ ∀ w ∈ C, Q z ≤ Q w - H/2*‖w-z‖^2 + ξ

theorem exact_solves {C : Set X} {Q : X → ℝ} {H : ℝ} {z : X}
    (hQ : StrongConvexOn C H Q) (hz : z ∈ C) (hmin : IsMinOn Q C z) :
    Solves C Q H 0 z := by
  refine ⟨hz, fun w hw ↦ ?_⟩
  have step (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      Q z ≤ Q w - (1-t)*(H/2*‖w-z‖^2) := by
    have hc := hQ.2 hz hw (sub_nonneg.mpr ht1) ht.le (show 1-t+t=1 by ring)
    have hm := hmin (hQ.1 hz hw (sub_nonneg.mpr ht1) ht.le (show 1-t+t=1 by ring))
    change Q z ≤ Q ((1-t) • z + t • w) at hm
    simp only [smul_eq_mul, norm_sub_rev z w] at hc
    apply le_of_mul_le_mul_left (a := t) _ ht
    linarith only [hc, hm]
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t ∧ t ≤ 1 :=
    Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (ge_mem_nhds (by norm_num : (0:ℝ)<1)))
  have hcont : Continuous (fun t : ℝ ↦ Q w - (1-t)*(H/2*‖w-z‖^2)) := by fun_prop
  have hh := le_of_tendsto_of_tendsto (g := fun t : ℝ ↦ Q w - (1-t)*(H/2*‖w-z‖^2))
    (f := fun _ : ℝ ↦ Q z) (b := nhdsWithin 0 (Ioi 0)) tendsto_const_nhds
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds) (ht.mono fun t ht ↦ step t ht.1 ht.2)
  simpa using hh

omit [InnerProductSpace ℝ X] in
/-- The descent proof with actual model functions, the measured step, and the true optimizer. -/
theorem accepted_guard {C : Set X} (m mh f : X → ℝ) {b z T next : X} {H p q u ξ : ℝ}
    (hH : 0 < H) (hb : b ∈ C) (ht : T ∈ C) (hbase : m b = f b)
    (htrue : Solves C (fun w ↦ m w + H/2*‖w-b‖^2) H 0 T)
    (hsolve : Solves C (fun w ↦ mh w + H/2*‖w-b‖^2) H ξ z)
    (herr : ∀ w ∈ C, |mh w - m w| ≤ p+q*‖w-b‖)
    (hval : f next ≤ mh z+H/4*‖z-b‖^2+p+q*‖z-b‖+2*u) :
    f next ≤ f b - (f b - m T - H/2*‖T-b‖^2)/2 + 2*p+2*u+2*q^2/H+ξ := by
  apply guard_descent (s := ‖z-b‖) (t := ‖T-b‖) hH
  · have hc := hsolve.2 T ht
    dsimp at hc
    have he := (abs_le.mp (herr T ht)).2
    nlinarith only [hc, he, hval, mul_nonneg hH.le (sq_nonneg ‖T-z‖)]
  · have hc := htrue.2 b hb
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, hbase, norm_sub_rev b T] at hc
    linarith

/-- A single accelerated update on the represented forward map and measured jet.
The weak chord bound and the pair error are supplied on the feasible domain. -/
theorem accepted_momentum {C : Set X} (g : X → ℝ) (φ : Y → ℝ) (F : X → Y)
    (J A : X →L[ℝ] Y) (R : Y) (x v z vnew best next : X)
    {a H M p q u B ρ r ξz ξv : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hH : 0 < H) (hHM : H ≤ M)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hg : ConvexOn ℝ C g)
    (hx : x ∈ C) (hv : v ∈ C) (hb : best ∈ C)
    (hB : ∀ x ∈ C, ∀ v ∈ C, ‖x-v‖ ≤ B)
    (hpair : ∀ w ∈ C, φ (F (blend a x v) + J (w-blend a x v)) ≤ φ (F w) +
      r/2*‖w-blend a x v‖^2)
    (hchord : φ (F (blend a x best)) ≤ (1-a)*φ (F x)+a*φ (F best) +
      ρ/2*a*(1-a)*‖x-best‖^2)
    (herr : ∀ w ∈ C, |φ (R+A (w-blend a x v))-φ (F (blend a x v)+J (w-blend a x v))| ≤
      p+q*‖w-blend a x v‖)
    (hz : Solves C (fun w ↦ φ (R+A (w-blend a x v))+g w+H/2*‖w-blend a x v‖^2) H ξz z)
    (haux : Solves C (fun w ↦ φ (R+A (a • (w-v)))+a*g w+M/2*a^2*‖w-v‖^2) (M*a^2) ξv vnew)
    (hval : φ (F next)+g next ≤ φ (R+A (z-blend a x v))+g z+H/4*‖z-blend a x v‖^2+
      p+2*u+q*‖z-blend a x v‖) :
    let gap := fun w ↦ φ (F w)+g w-(φ (F best)+g best)
    gap next+M/2*a^2*‖best-vnew‖^2 ≤ (1-a)*gap x + M/2*a^2*‖best-v‖^2 +
      (ρ*a*(1-a)+r*a^2)*B^2/2 + 2*p+2*u+q*a*B+q^2/H+ξz+ξv := by
  let y := blend a x v
  let w := blend a x vnew
  let wstar := blend a x best
  have mem (t : X) (ht : t ∈ C) : blend a x t ∈ C :=
    hg.1 hx ht (sub_nonneg.mpr ha1) ha (by ring)
  have cz := hz.2 w (mem _ haux.1)
  have cv := haux.2 best hb
  have cg := hg.2 hx haux.1 (sub_nonneg.mpr ha1) ha (show 1-a+a=1 by ring)
  have cp := hpair wstar (mem _ hb)
  have ce := (abs_le.mp (herr wstar (mem _ hb))).2
  dsimp [w, wstar] at cz cp ce
  dsimp at cv
  rw [blend_difference, norm_smul, Real.norm_of_nonneg ha] at cz cp ce
  simp only [smul_eq_mul] at cg
  have dh := hB best hb v hv
  have dx := hB x hx best hb
  have dh2 := pow_le_pow_left₀ (norm_nonneg _) dh 2
  have dx2 := pow_le_pow_left₀ (norm_nonneg _) dx 2
  have eqg : g (blend a x vnew) ≤ (1-a)*g x + a*g vnew := cg
  apply momentum_step (zlen := ‖z-y‖) (vlen := ‖vnew-v‖)
    (modelZ := φ (R+A (z-y))+g z) (modelW := φ (R+A (a • (vnew-v)))+g w)
    (modelV := φ (R+A (a • (vnew-v)))) (modelStar := φ (R+A (a • (best-v))))
    (φold := φ (F x)) (φstar := φ (F best)) (gx := g x) (gs := g best) (gv := g vnew)
    hHM hH hval
  · dsimp [y,w]
    nlinarith only [cz, mul_nonneg hH.le (sq_nonneg ‖blend a x vnew-z‖)]
  · dsimp [w]
    linarith only [eqg]
  · nlinarith only [cv]
  · have h₁ := mul_le_mul_of_nonneg_left dh (mul_nonneg hq ha)
    have h₂ := mul_le_mul_of_nonneg_left dh2 (mul_nonneg hr (sq_nonneg a))
    have h₃ := mul_le_mul_of_nonneg_left dx2 (mul_nonneg (mul_nonneg hρ ha)
      (sub_nonneg.mpr ha1))
    nlinarith only [cp, ce, hchord, h₁, h₂, h₃]
  · rfl
  · rfl

end
end AcceleratedGN
