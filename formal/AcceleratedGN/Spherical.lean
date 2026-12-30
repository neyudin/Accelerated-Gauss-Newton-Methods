import AcceleratedGN.Statistical
import Mathlib

/-! The uniform spherical population used in the exact finite-sample risk comparison. -/

namespace AcceleratedGN.Spherical

open MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped RealInnerProductSpace ENNReal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]

noncomputable def radial (r : ℝ) (x : E) : E := (r/‖x‖) • x

theorem measurable_radial (r : ℝ) : Measurable (radial (E := E) r) := by unfold radial; fun_prop

noncomputable def law (r : ℝ) : Measure E := (stdGaussian E).map (radial r)

instance (r : ℝ) : IsProbabilityMeasure (law (E := E) r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_radial r).aemeasurable).mpr inferInstance

theorem invariant (r : ℝ) (e : E ≃ₗᵢ[ℝ] E) : MeasurePreserving e (law r) (law r) := by
  refine ⟨e.continuous.measurable,?_⟩
  have he : ⇑e ∘ (radial r)=(radial r) ∘ ⇑e := by
    funext x
    simp [radial]
  rw [law,Measure.map_map e.continuous.measurable (measurable_radial r),he,
    ← Measure.map_map (measurable_radial r) e.continuous.measurable,stdGaussian_map]

theorem nonzero_draw [Nonempty ι] (b : OrthonormalBasis ι ℝ E) :
    ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  let e := (EuclideanSpace.basisFun ι ℝ).equiv b (Equiv.refl ι)
  have hm : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (⇑e ∘ (toLp 2)) = stdGaussian E := by
    rw [← Measure.map_map e.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian, stdGaussian_map]
  have hmeas : Measurable (⇑e ∘ (toLp 2)) := e.continuous.measurable.comp (by fun_prop)
  have hpre : (⇑e ∘ (toLp 2)) ⁻¹' ({0} : Set E) = ({0} : Set (ι → ℝ)) := by
    ext x
    simp [e]
  have hzero : stdGaussian E {0} = 0 := by
    rw [← hm,Measure.map_apply hmeas (measurableSet_singleton _),hpre]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton _
  simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using hzero

theorem norm_ae [Nonempty ι] (b : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ x ∂law (E := E) r, ‖x‖=r := by
  apply (ae_map_iff (measurable_radial r).aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
  filter_upwards [nonzero_draw b] with x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp [radial,norm_smul,Real.norm_of_nonneg (div_nonneg hr hn.le),hn.ne']

theorem equal_second_moments (r : ℝ) (u v : E) (h : ‖u‖=‖v‖) :
    (∫ x, ⟪u,x⟫^2 ∂law r) = ∫ x, ⟪v,x⟫^2 ∂law r := by
  let e := (ℝ ∙ (u-v))ᗮ.reflection
  have huv : e u=v := Submodule.reflection_sub h
  have hmap := (invariant r e).integral_comp e.toHomeomorph.measurableEmbedding (fun x ↦ ⟪v,x⟫^2)
  simpa only [←huv,e.inner_map_map] using hmap

theorem coordinate_variance [Nonempty ι] (b : OrthonormalBasis ι ℝ E) (i : ι) {r : ℝ}
    (hr : 0 ≤ r) : (∫ x, ⟪b i,x⟫^2 ∂law r) = r^2 / Fintype.card ι := by
  have hn := norm_ae b hr
  have hi (j : ι) : Integrable (fun x : E ↦ ⟪b j,x⟫^2) (law r) := by
    apply Integrable.mono' (integrable_const (r^2)) (by fun_prop)
    filter_upwards [hn] with x hx
    have hb := abs_real_inner_le_norm (b j) x
    rw [b.orthonormal.norm_eq_one j,hx,one_mul] at hb
    simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hsum : (∫ x, ∑ j, ⟪b j,x⟫^2 ∂law r) = r^2 := by
    simp_rw [b.sum_sq_inner_right]
    calc
      _ = ∫ _x : E, r^2 ∂law r := integral_congr_ae (hn.mono fun _ hx ↦ by rw [hx])
      _ = _ := by simp
  rw [integral_finsetSum _ (fun j _ ↦ hi j)] at hsum
  have he (j : ι) := equal_second_moments r (b j) (b i) (by simp)
  simp_rw [he] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card ι:ℝ)≠0)).mpr
  linarith

theorem projection_variance [Nonempty ι] (b : OrthonormalBasis ι ℝ E) (q : E) {r : ℝ}
    (hr : 0 ≤ r) : (∫ x, ⟪q,x⟫^2 ∂law r) = ‖q‖^2*r^2 / Fintype.card ι := by
  classical
  let i : ι := Classical.choice ‹Nonempty ι›
  have hnorm : ‖q‖=‖‖q‖ • b i‖ := by simp [norm_smul]
  rw [equal_second_moments r q (‖q‖ • b i) hnorm]
  simp_rw [real_inner_smul_left,mul_pow]
  rw [integral_const_mul,coordinate_variance b i hr]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The coordinate contrasts of the sampled values are perpendicular to their sample
mean direction. Reflection preserves every contrast and reverses the mean coordinate. -/
theorem reflected_coordinates (q c x : E) (hc : ⟪q,c⟫=0) :
    let e := (ℝ ∙ q)ᗮ.reflection
    ⟪q,e x⟫ = -⟪q,x⟫ ∧ ⟪c,e x⟫ = ⟪c,x⟫ := by
  let e := (ℝ ∙ q)ᗮ.reflection
  have hq : e q = -q := Submodule.reflection_orthogonalComplement_singleton_eq_neg q
  have hc' : e c=c := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hc
  have h₁ := e.inner_map_map q x
  have h₂ := e.inner_map_map c x
  rw [hq,inner_neg_left] at h₁
  rw [hc'] at h₂
  exact ⟨by change ⟪q,e x⟫ = _; linarith, h₂⟩

end AcceleratedGN.Spherical
