import AcceleratedGN.Gaussian
import AcceleratedGN.Packing
import AcceleratedGN.Sketch

/-! From Gaussian row projections to a uniform squared-norm bound on a fixed subspace. -/

namespace AcceleratedGN.Embedding

open Set Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem maximizer [Nontrivial E] (T : E →L[ℝ] E) (hs : T.IsSymmetric) :
    ∃ x : E, ‖x‖=1 ∧ ‖T‖=|⟪T x,x⟫| := by
  have hn : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hn
    (f := fun x : E ↦ |⟪T x,x⟫|) (by fun_prop)
  have hx' : ‖x‖=1 := by simpa [mem_sphere] using hx
  refine ⟨x,hx',le_antisymm ?_ ?_⟩
  · rw [T.norm_eq_iSup_rayleighQuotient hs]
    apply ciSup_le
    intro z
    by_cases hz : z=0
    · simp [hz]
    let y := ‖z‖⁻¹ • z
    have hy : ‖y‖=1 := by simp [y,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),hz]
    have h := hmax (show y ∈ sphere (0:E) 1 by simpa [mem_sphere] using hy)
    change |⟪T y,y⟫| ≤ _ at h
    have e := T.rayleigh_smul z (c := (‖z‖⁻¹:ℝ)) (inv_ne_zero (norm_ne_zero_iff.mpr hz))
    change T.rayleighQuotient y=T.rayleighQuotient z at e
    rw [← e]
    simpa [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,hy] using h
  · simpa [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,hx'] using T.rayleighQuotient_le_norm x

noncomputable def gramError {l : ℕ} (rows : Fin l → E) : E →L[ℝ] E :=
  (l:ℝ)⁻¹ • (∑ i, rankOne ℝ (rows i) (rows i)) - ContinuousLinearMap.id ℝ E

omit [FiniteDimensional ℝ E] in
theorem gram_form {l : ℕ} (r : Fin l → E) (x y : E) :
    ⟪gramError r x,y⟫=(l:ℝ)⁻¹*(∑ i, ⟪x,r i⟫*⟪y,r i⟫)-⟪x,y⟫ := by
  simp only [gramError,sub_apply,smul_apply,sum_apply,ContinuousLinearMap.id_apply,
    inner_sub_left,real_inner_smul_left,sum_inner,rankOne_def,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (r i) x,real_inner_comm (r i) y]

/-- The sampled rows may live in an ambient space of any dimension. Only the isometric
image of E is tested, so the net and dimension in the bound belong to E. -/
theorem subspace_tail {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (U : E →ₗᵢ[ℝ] V) {l : ℕ} (hl : 0 < l)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (Measure.pi (fun _ : Fin l ↦ stdGaussian V)).real
      {r | ∃ x : E, |(∑ i, ⟪U x,r i⟫^2)/(l:ℝ) - ‖x‖^2| > η*‖x‖^2}
    ≤ 2*9^(Module.finrank ℝ E)*Real.exp (-(l:ℝ)*η^2/32) := by
  classical
  let μ := Measure.pi (fun _ : Fin l ↦ stdGaussian V)
  let bad := fun y : E ↦ {r : Fin l → V | |(∑ i, ⟪U y,r i⟫^2)-(l:ℝ)| > l*(η/2)}
  let fail := {r : Fin l → V | ∃ x : E, |(∑ i, ⟪U x,r i⟫^2)/(l:ℝ) - ‖x‖^2| > η*‖x‖^2}
  let _ : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨net,hn,hu,hcover⟩ := AcceleratedGN.Packing.quarter_net (volume : Measure E)
  have hfixed (y : E) (hy : y ∈ net) := AcceleratedGN.Gaussian.fixed_direction (U y) (by rw [U.norm_map,hu y hy])
    l (show 0 < η/2 by linarith) (show η/2 < 1 by linarith)
  apply AcceleratedGN.Sketch.gaussian_net_tail μ net bad fail (Module.finrank ℝ E) (by exact_mod_cast hn) _ hfixed
  intro r hr
  obtain ⟨x,hx⟩ := hr
  change η*‖x‖^2 < |(∑ i, ⟪U x,r i⟫^2)/(l:ℝ)-‖x‖^2| at hx
  have hx0 : x≠0 := by rintro rfl; simp at hx
  let : Nontrivial E := ⟨⟨x,0,hx0⟩⟩
  let rows := fun i ↦ U.toContinuousLinearMap.adjoint (r i)
  let T := gramError rows
  have hsym : T.IsSymmetric := by
    intro u v
    change ⟪gramError rows u,v⟫=⟪u,gramError rows v⟫
    rw [real_inner_comm (gramError rows v) u,gram_form,gram_form,real_inner_comm u v]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  obtain ⟨z,hz,hmax⟩ := maximizer T hsym
  have hdiag (v : E) : ⟪T v,v⟫=(∑ i, ⟪U v,r i⟫^2)/(l:ℝ)-‖v‖^2 := by
    rw [gram_form,real_inner_self_eq_norm_sq]
    simp only [sq,div_eq_inv_mul,rows,ContinuousLinearMap.adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap]
  by_contra hnobad
  have hnet (y : E) (hy : y ∈ net) : |⟪T y,y⟫| ≤ η/2 := by
    have hnot : r ∉ bad y := fun h ↦ hnobad (mem_iUnion₂.mpr ⟨y,hy,h⟩)
    change ¬ (l:ℝ)*(η/2) < _ at hnot
    rw [hdiag,hu y hy,one_pow]
    have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
    rw [show (∑ i, ⟪U y,r i⟫^2)/(l:ℝ)-1=((∑ i, ⟪U y,r i⟫^2)-l)/l by field_simp,
      abs_div, abs_of_pos hlr, div_le_iff₀ hlr]
    linarith [le_of_not_gt hnot]
  obtain ⟨y,hy,hzy⟩ := hcover z hz
  have hT := AcceleratedGN.Sketch.from_net T net hz hmax ⟨y,hy,by simpa [dist_eq_norm] using hzy⟩ hu hnet
  rw [← hdiag] at hx
  have hbound := (abs_real_inner_le_norm (T x) x).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x))
  nlinarith only [hx,hbound,mul_le_mul_of_nonneg_right hT (sq_nonneg ‖x‖)]

theorem dimension_bound {l d η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (h : 32/η^2*(d*Real.log 9+Real.log (2/δ)) ≤ l) :
    2*Real.exp (d*Real.log 9)*Real.exp (-l*η^2/32) ≤ δ := by
  have hn : η^2 ≠ 0 := ne_of_gt (sq_pos_of_pos hη)
  have hp := mul_le_mul_of_nonneg_right h (sq_nonneg η)
  field_simp [hn] at hp
  rw [Real.log_div (by norm_num) hδ.ne'] at hp
  conv_lhs => lhs; lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_log hδ]
  exact Real.exp_le_exp.mpr (by linarith)

theorem gaussian_embedding {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (U : E →ₗᵢ[ℝ] V)
    {l : ℕ} (hl : 0 < l) {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ)
    (hdim : 32/η^2*((Module.finrank ℝ E:ℝ)*Real.log 9+Real.log (2/δ)) ≤ l) :
    (Measure.pi (fun _ : Fin l ↦ stdGaussian V)).real
      {r | ∃ x : E, |(∑ i, ⟪U x,r i⟫^2)/(l:ℝ) - ‖x‖^2| > η*‖x‖^2} ≤ δ := by
  apply (subspace_tail U hl hη hη1).trans
  have h := dimension_bound hη hδ hdim
  rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<9)] at h

end AcceleratedGN.Embedding
