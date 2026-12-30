import AcceleratedGN.Statistical
import AcceleratedGN.Finite

/-! The diffuse-location Bayes bound for arbitrary measurable estimators. Nonnegative
integrals also cover estimators with infinite squared risk. -/

namespace AcceleratedGN.LocationRisk

open Set MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem window {A R u : ℝ} (hu : |u| ≤ R) (h : ℝ → ℝ) :
    (∫⁻ y in Icc (-A+R) (A-R), ENNReal.ofReal ((h y-y+u)^2)) ≤
    ∫⁻ θ in Icc (-A) A, ENNReal.ofReal ((h (θ+u)-θ)^2) := by
  let v := fun y : ℝ ↦ ENNReal.ofReal ((h y-y+u)^2)
  have sub : Icc (-A+R) (A-R) ⊆ (fun θ : ℝ ↦ θ+u) '' Icc (-A) A := by
    intro y hy
    refine ⟨y-u,⟨?_,?_⟩,by ring⟩ <;> linarith [hy.1,hy.2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have ht := (measurePreserving_add_right volume u).setLIntegral_comp_emb
    (Homeomorph.addRight u).measurableEmbedding v (Icc (-A) A)
  apply (lintegral_mono_set (f := v) sub).trans
  rw [← ht]
  apply le_of_eq
  apply lintegral_congr
  intro θ
  dsimp [v]
  congr 2
  ring

/-- For a uniform location on [-A,A], divide the right side by 2A. The remaining
factor on the left is exactly 1-R/A. The seed may be included in Ω. -/
theorem bayes (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (u : Ω → ℝ) (h : Ω → ℝ → ℝ) (hu : Measurable u)
    (hh : Measurable (Function.uncurry h)) (flip : ∀ ω, u (T ω) = -u ω)
    (same : ∀ ω y, h (T ω) y=h ω y) {R A : ℝ} (hR : ∀ᵐ ω ∂μ, |u ω| ≤ R) :
    ENNReal.ofReal (2*(A-R))*(∫⁻ ω, ENNReal.ofReal ((u ω)^2) ∂μ) ≤
      ∫⁻ ω, (∫⁻ θ in Icc (-A) A, ENNReal.ofReal ((h ω (θ+u ω)-θ)^2)) ∂μ := by
  let W := Icc (-A+R) (A-R)
  let p := fun ω y ↦ ENNReal.ofReal ((h ω y-y+u ω)^2)
  let m := fun ω y ↦ ENNReal.ofReal ((h ω y-y-u ω)^2)
  let v := fun ω ↦ ENNReal.ofReal ((u ω)^2)
  have pm : Measurable (Function.uncurry p) :=
    ENNReal.measurable_ofReal.comp (((hh.sub measurable_snd).add (hu.comp measurable_fst)).pow_const 2)
  have vv : Measurable v := ENNReal.measurable_ofReal.comp (hu.pow_const 2)
  have pw ω y : 2*v ω ≤ p ω y+m ω y := by
    dsimp [v,p,m]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have h1 := ENNReal.ofReal_le_ofReal (show 2*(u ω)^2 ≤ (h ω y-y+u ω)^2+(h ω y-y-u ω)^2 by
      nlinarith [sq_nonneg (h ω y-y)])
    simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] using h1
  have hpair ω : (2*v ω)*volume W ≤ (∫⁻ y in W, p ω y)+(∫⁻ y in W, m ω y) := by
    have hpω : Measurable (p ω) := pm.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hpω]
    simpa using (lintegral_mono (μ := volume.restrict W) (pw ω))
  have hsum := lintegral_mono (μ := μ) hpair
  have hpmeas : Measurable (fun ω ↦ ∫⁻ y in W, p ω y) := pm.lintegral_prod_right'
  rw [lintegral_add_left hpmeas] at hsum
  have eqflip := hT.lintegral_comp_emb T.measurableEmbedding (fun ω ↦ ∫⁻ y in W, p ω y)
  change (∫⁻ ω, (∫⁻ y in W, p (T ω) y) ∂μ) = _ at eqflip
  have hf ω y : p (T ω) y=m ω y := by simp [p,m,same,flip,sub_eq_add_neg]
  simp only [hf] at eqflip
  rw [eqflip,← two_mul] at hsum
  have hwidth : volume W=ENNReal.ofReal (2*(A-R)) := by rw [Real.volume_Icc]; congr 1; ring
  have e : (∫⁻ ω, (2*v ω)*volume W ∂μ)=2*(volume W*∫⁻ ω, v ω ∂μ) := by
    rw [lintegral_mul_const' _ _ (by rw [hwidth]; exact ENNReal.ofReal_ne_top),lintegral_const_mul _ vv]
    ac_rfl
  rw [e] at hsum
  have cancel := mul_le_mul (le_refl ((2:ℝ≥0∞)⁻¹)) hsum (by positivity) (by positivity)
  simp only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul] at cancel
  rw [hwidth] at cancel
  apply cancel.trans
  apply lintegral_mono_ae
  filter_upwards [hR] with ω hω
  exact window (A := A) hω (h ω)

/-- A uniform risk guarantee controls every diffuse location prior. Integrate it, then
let the width of the location interval tend to infinity. -/
theorem minimax_lower (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (u : Ω → ℝ) (h : Ω → ℝ → ℝ)
    (hu : Measurable u) (hh : Measurable (Function.uncurry h))
    (flip : ∀ ω, u (T ω) = -u ω) (same : ∀ ω y, h (T ω) y=h ω y)
    {R risk variance : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ risk) (hv : 0 ≤ variance)
    (bound : ∀ᵐ ω ∂μ, |u ω| ≤ R) (var : (∫⁻ ω, ENNReal.ofReal ((u ω)^2) ∂μ)=ENNReal.ofReal variance)
    (uniform : ∀ θ : ℝ, (∫⁻ ω, ENNReal.ofReal ((h ω (θ+u ω)-θ)^2) ∂μ) ≤ ENNReal.ofReal risk) :
    variance ≤ risk := by
  apply AcceleratedGN.Finite.diffuse_lower hv hR
  intro A hA
  have hA0 := hR.trans_lt hA
  let ν := volume.restrict (Icc (-A) A)
  let loss := fun p : Ω×ℝ ↦ ENNReal.ofReal ((h p.1 (p.2+u p.1)-p.2)^2)
  have mloss : Measurable loss := by
    have mh := hh.comp (measurable_fst.prodMk (measurable_snd.add (hu.comp measurable_fst)))
    exact ENNReal.measurable_ofReal.comp ((mh.sub measurable_snd).pow_const 2)
  have h1 := bayes μ T hT u h hu hh flip same (A := A) bound
  rw [var] at h1
  change _ ≤ ∫⁻ ω, (∫⁻ θ, loss (ω,θ) ∂ν) ∂μ at h1
  rw [lintegral_lintegral_swap mloss.aemeasurable] at h1
  have h2 := lintegral_mono (μ := ν) uniform
  have vol : ν univ=ENNReal.ofReal (2*A) := by
    simp only [ν,Measure.restrict_apply_univ,Real.volume_Icc]; congr 1; ring
  rw [lintegral_const,vol] at h2
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_mul (by linarith),← ENNReal.ofReal_mul hr] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ risk*(2*A))).1 h3
  apply (mul_le_mul_iff_of_pos_right hA0).mp
  have e : (1-R/A)*variance*A=(A-R)*variance := by field_simp
  rw [e]; linarith

end AcceleratedGN.LocationRisk
