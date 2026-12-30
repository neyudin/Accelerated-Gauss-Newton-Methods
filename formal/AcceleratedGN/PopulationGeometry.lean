import AcceleratedGN.Spherical
import AcceleratedGN.LocationRisk

/-! Coordinates of the sample-mean direction in the zero-sum population hyperplane. -/

namespace AcceleratedGN.PopulationGeometry

open Finset Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def direction (S : Finset ι) (i : ι) : ℝ :=
  (if i ∈ S then 1/(S.card:ℝ) else 0)-1/(Fintype.card ι:ℝ)

theorem centered (S : Finset ι) (hS : S.Nonempty) :
    ∑ i, direction S i=0 := by
  have hb : (S.card:ℝ)≠0 := by exact_mod_cast hS.card_pos.ne'
  have hT : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast (hS.card_pos.trans_le S.card_le_univ).ne'
  simp [direction,Finset.sum_sub_distrib,hb,hT]

theorem projection (S : Finset ι) (v : ι → ℝ) (hv : ∑ i, v i=0) :
    ∑ i, direction S i*v i=(∑ i ∈ S, v i)/(S.card:ℝ) := by
  simp only [direction,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hv,mul_zero,sub_zero]
  simp [ite_mul,← Finset.mul_sum,div_eq_inv_mul]

theorem norm_sq (S : Finset ι) (hS : S.Nonempty) :
    ∑ i, (direction S i)^2 = ((Fintype.card ι:ℝ)-S.card)/(S.card*Fintype.card ι) := by
  let a : ι → ℝ := fun i ↦ if i∈S then 1/(S.card:ℝ) else 0
  have hb : (S.card:ℝ)≠0 := by exact_mod_cast hS.card_pos.ne'
  have hT : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast (hS.card_pos.trans_le S.card_le_univ).ne'
  have total : ∑ i, a i=1 := by simp [a,hb]
  have squares : ∑ i, (a i)^2=1/(S.card:ℝ) := by
    simp [a,ite_pow,Finset.sum_ite_mem]; field_simp
  have formula (i : ι) : (direction S i)^2=(a i)^2 - a i*(2/(Fintype.card ι:ℝ))+(1/(Fintype.card ι:ℝ))^2 := by
    dsimp [direction,a]; ring
  simp_rw [formula]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,total,squares]
  simp only [sum_const,card_univ,nsmul_eq_mul,one_mul]
  field_simp
  ring

theorem sample_coordinate (S : Finset ι) {i : ι} (hi : i∈S) :
    direction S i=∑ j, (direction S j)^2 := by
  rw [norm_sq S ⟨i,hi⟩]
  simp only [direction,ite_eq_left hi]
  have hb : (S.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  have hT : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast ((Finset.card_pos.mpr ⟨i,hi⟩).trans_le S.card_le_univ).ne'
  field_simp

/-- Given the projection variance on a radius-√T σ sphere of dimension T-1, this
is exactly the finite-population variance of the sample mean. -/
theorem projected_variance {T b σ : ℝ} (hT : 1 < T) (hb : 0 < b) :
    (T-b)/(b*T)*(T*σ^2)/(T-1)=σ^2*(T-b)/(b*(T-1)) := by
  field_simp [show T≠0 by linarith]

end AcceleratedGN.PopulationGeometry
