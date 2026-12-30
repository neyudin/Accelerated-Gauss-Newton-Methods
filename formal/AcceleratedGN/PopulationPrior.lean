import AcceleratedGN.PopulationGeometry

/-! The spherical prior on zero-mean populations and the observed contrasts. -/

namespace AcceleratedGN.PopulationPrior

open Set Finset MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def ones : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ 1
noncomputable def centered (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (ℝ ∙ (ones : EuclideanSpace ℝ ι))ᗮ

omit [DecidableEq ι] in
theorem zero_sum (x : EuclideanSpace ℝ ι) : x∈centered ι ↔ ∑ i, x i=0 := by
  rw [centered,Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [PiLp.inner_apply,ones]

noncomputable def q (S : Finset ι) (hS : S.Nonempty) : centered ι :=
  ⟨WithLp.toLp 2 (PopulationGeometry.direction S), (zero_sum _).2 (PopulationGeometry.centered S hS)⟩

theorem projection (S : Finset ι) (hS : S.Nonempty) (x : centered ι) :
    ⟪q S hS,x⟫=(∑ i∈S, (x.val i))/(S.card:ℝ) := by
  change ⟪(q S hS).val,x.val⟫=_
  simpa [PiLp.inner_apply,q,Real.inner_apply,mul_comm] using PopulationGeometry.projection S
    (fun i ↦ x.val i) ((zero_sum x.val).1 x.property)

theorem norm_direction (S : Finset ι) (hS : S.Nonempty) :
    ‖q S hS‖^2=((Fintype.card ι:ℝ)-S.card)/(S.card*Fintype.card ι) := by
  change ‖(q S hS).val‖^2=_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact PopulationGeometry.norm_sq S hS

omit [DecidableEq ι] in
theorem dimension [Nonempty ι] : Module.finrank ℝ (centered ι)=Fintype.card ι-1 := by
  have hn : (ones : EuclideanSpace ℝ ι)≠0 := by
    intro h
    have H := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) h
    simp [ones] at H
  have h := (ℝ ∙ (ones : EuclideanSpace ℝ ι)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,finrank_euclideanSpace] at h
  change 1+Module.finrank ℝ (centered ι)=Fintype.card ι at h
  omega

theorem contrasts (S : Finset ι) (hS : S.Nonempty) (hlt : S.card < Fintype.card ι)
    (x : centered ι) (i : ι) (hi : i∈S) :
    let v := q S hS
    let T := (ℝ ∙ v)ᗮ.reflection
    ⟪v,T x⟫ = -⟪v,x⟫ ∧ (T x).val i-⟪v,T x⟫=x.val i-⟪v,x⟫ := by
  let v := q S hS
  let T := (ℝ ∙ v)ᗮ.reflection
  have hu : ⟪v,T x⟫ = -⟪v,x⟫ :=
    (AcceleratedGN.Spherical.reflected_coordinates v 0 x (by simp)).1
  have hqpos : 0 < ‖v‖^2 := by
    change 0 < ‖q S hS‖^2
    rw [norm_direction]
    have hb : 0 < (S.card:ℝ) := by exact_mod_cast hS.card_pos
    have ht : (S.card:ℝ)<Fintype.card ι := by exact_mod_cast hlt
    exact div_pos (sub_pos.mpr ht) (mul_pos hb (hb.trans ht))
  have hv : v.val i=‖v‖^2 := by
    rw [show ‖v‖^2=((Fintype.card ι:ℝ)-S.card)/(S.card*Fintype.card ι) from norm_direction S hS]
    exact (PopulationGeometry.sample_coordinate S hi).trans (PopulationGeometry.norm_sq S hS)
  refine ⟨hu,?_⟩
  change (T x).val i-⟪v,T x⟫=x.val i-⟪v,x⟫
  rw [hu]
  have hT : T x = -(2 • (⟪v,x⟫/‖v‖^2) • v-x) := by
    rw [show T x=(ℝ ∙ v)ᗮ.reflection x from rfl,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    simp
  rw [hT]
  change -(2 • ((⟪v,x⟫/‖v‖^2)*v.val i)-x.val i)- -⟪v,x⟫=_
  rw [hv,div_mul_cancel₀ _ hqpos.ne',two_smul]
  ring

noncomputable def reorder (e : Equiv.Perm ι) (x : centered ι) : centered ι :=
  ⟨WithLp.toLp 2 (fun j ↦ x.val (e j)), (zero_sum _).2
    ((Equiv.sum_comp e (fun j ↦ x.val j)).trans ((zero_sum x.val).1 x.property))⟩

noncomputable def permute (e : Equiv.Perm ι) : centered ι ≃ₗᵢ[ℝ] centered ι where
  toFun := reorder e
  invFun := reorder e.symm
  left_inv x := by ext j; change x.val (e (e.symm j))=x.val j; rw [e.apply_symm_apply]
  right_inv x := by ext j; change x.val (e.symm (e j))=x.val j; rw [e.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have h := Equiv.sum_comp e (fun j ↦ (x.val j)^2)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(reorder e x).val‖^2=‖x.val‖^2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact h

omit [DecidableEq ι] in
theorem exchangeable (e : Equiv.Perm ι) (r : ℝ) :
    MeasurePreserving (reorder e) (AcceleratedGN.Spherical.law r) (AcceleratedGN.Spherical.law r) :=
  AcceleratedGN.Spherical.invariant r (permute e)

theorem moment [Nonempty ι] (S : Finset ι) (hS : S.Nonempty) (hT : 2 ≤ Fintype.card ι)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    (∫ x, ⟪q S hS,x⟫^2 ∂AcceleratedGN.Spherical.law (Real.sqrt (Fintype.card ι)*σ)) =
      σ^2*((Fintype.card ι:ℝ)-S.card)/(S.card*((Fintype.card ι:ℝ)-1)) := by
  let X := centered ι
  let dim := Module.finrank ℝ X
  have he : dim=Fintype.card ι-1 := dimension
  let : NeZero dim := ⟨by omega⟩
  let b := stdOrthonormalBasis ℝ X
  have H := AcceleratedGN.Spherical.projection_variance b (q S hS)
    (r := Real.sqrt (Fintype.card ι)*σ) (by positivity)
  rw [Fintype.card_fin,norm_direction,mul_pow,Real.sq_sqrt (by positivity),dimension,Nat.cast_sub (by omega : 1≤Fintype.card ι),Nat.cast_one] at H
  rw [H]
  exact PopulationGeometry.projected_variance (by exact_mod_cast (show 1 < Fintype.card ι by omega))
    (by exact_mod_cast hS.card_pos)

end AcceleratedGN.PopulationPrior
