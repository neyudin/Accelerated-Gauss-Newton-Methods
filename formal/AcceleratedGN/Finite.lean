import AcceleratedGN.Oracle

/-! Sampling without replacement as an average over all fixed-cardinality subsets. -/

namespace AcceleratedGN.Finite

open Finset
open scoped RealInnerProductSpace

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem subset_sum_sq (z : ι → X) (s : Finset ι) :
    ‖∑ i ∈ s, z i‖^2 =
      ∑ i, ∑ j, if {i,j} ⊆ s then ⟪z i,z j⟫ else 0 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  have hrow (i : ι) :
      (∑ j, if ({i,j} : Finset ι) ⊆ s then ⟪z i,z j⟫ else 0) =
        if i ∈ s then ∑ j ∈ s, ⟪z i,z j⟫ else 0 := by
    by_cases hi : i ∈ s
    · simp [hi, Finset.sum_ite_mem, Finset.insert_subset_iff]
    · simp [hi, Finset.insert_subset_iff]
  simp_rw [hrow]
  simp [Finset.sum_ite_mem]

theorem inclusion_single (t b : ℕ) :
    ((t.choose b : ℕ) : ℝ)*(t+1) = ((t+1).choose (b+1) : ℕ)*(b+1:ℝ) := by
  rw [mul_comm ((t.choose b : ℕ) : ℝ)]
  exact_mod_cast Nat.add_one_mul_choose_eq t b

theorem inclusion_pair (t b : ℕ) :
    ((t.choose b : ℕ) : ℝ)*(t+1)*(t+2) =
      (((t+2).choose (b+2) : ℕ) : ℝ)*(b+1)*(b+2) := by
  have h₁ := inclusion_single t b
  have h₂ := inclusion_single (t+1) (b+1)
  push_cast at h₂
  linear_combination (t+2:ℝ)*h₁+(b+1:ℝ)*h₂

theorem subset_second_moment (z : ι → X) (hc : ∑ i, z i = 0) (t b : ℕ)
    (hT : Fintype.card ι=t+2) (hbt : b ≤ t) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard (b+2), ‖∑ i ∈ s, z i‖^2) /
      (((t+2).choose (b+2) : ℕ) : ℝ) / (b+2:ℝ)^2 =
      ((t+2:ℝ)-(b+2))/((b+2:ℝ)*(t+1)) * ((∑ i, ‖z i‖^2)/(t+2:ℝ)) := by
  classical
  let family := (Finset.univ : Finset ι).powersetCard (b+2)
  let a : ℝ := (t+1).choose (b+1)
  let c : ℝ := t.choose b
  have hit (i j : ι) :
      (∑ s ∈ family, if {i,j} ⊆ s then ⟪z i,z j⟫ else 0) =
        (if i=j then a else c)*⟪z i,z j⟫ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hp := Finset.card_filter_powersetCard_subset ({i,j} : Finset ι) Finset.univ
      (b+2) (Finset.subset_univ _) (by
        apply le_trans (Finset.card_insert_le _ _)
        simp)
    by_cases hij : i=j
    · subst j
      simpa [family,a,hT] using congrArg (fun n : ℕ ↦ (n:ℝ)*⟪z i,z i⟫) hp
    · simpa [family,c,hT,hij] using congrArg (fun n : ℕ ↦ (n:ℝ)*⟪z i,z j⟫) hp
  have hrow (i : ι) : (∑ j, (if i=j then a else c)*⟪z i,z j⟫) =
      (a-c)*‖z i‖^2 := by
    have hr (j : ι) : (if i=j then a else c)*⟪z i,z j⟫ =
        (if j=i then (a-c)*⟪z i,z i⟫ else 0)+c*⟪z i,z j⟫ := by
      by_cases he : i=j
      · subst j; simp; ring
      · simp [he, Ne.symm he]
    simp_rw [hr]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hc, inner_zero_right]
    simp
  have he : (∑ s ∈ family, ‖∑ i ∈ s, z i‖^2) = (a-c)* ∑ i, ‖z i‖^2 := by
    simp_rw [subset_sum_sq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := family), hit, hrow]
    exact (Finset.mul_sum ..).symm
  change (∑ s ∈ family, _) / _ / _ = _
  rw [he]
  let n : ℝ := (t+2).choose (b+2)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.choose_pos (by omega : b+2 ≤ t+2)
  have ha := inclusion_single (t+1) (b+1)
  have hpair := inclusion_pair t b
  change a*((t+1:ℕ)+1:ℝ)=n*((b+1:ℕ)+1:ℝ) at ha
  change c*((t:ℝ)+1)*(t+2)=n*((b:ℝ)+1)*(b+2) at hpair
  push_cast at ha
  have ha' : a*(t+2:ℝ)=n*(b+2:ℝ) := by linarith
  have hcoef : (a-c)*(t+2:ℝ)*(t+1) = n*(b+2:ℝ)*((t+2:ℝ)-(b+2)) := by
    linear_combination (t+1:ℝ)*ha'-hpair
  change (a-c)*_ / n / _ = _
  field_simp
  linear_combination (∑ i, ‖z i‖^2)*hcoef

theorem subset_mse (z : ι → X) (hc : ∑ i, z i = 0) {T b : ℕ}
    (hT : Fintype.card ι=T) (hT' : 2 ≤ T) (hb : 1 ≤ b) (hbt : b ≤ T) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard b, ‖(b:ℝ)⁻¹ • ∑ i ∈ s, z i‖^2) /
      (T.choose b : ℝ) = ((T:ℝ)-b)/(b*((T:ℝ)-1))*((∑ i, ‖z i‖^2)/(T:ℝ)) := by
  have hn (s : Finset ι) :
      ‖(b:ℝ)⁻¹ • ∑ i ∈ s, z i‖^2 = ‖∑ i ∈ s, z i‖^2/(b:ℝ)^2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow]
    ring
  simp_rw [hn]
  rw [← Finset.sum_div,div_right_comm]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hT'
  rw [Nat.add_comm 2 t] at *
  by_cases ho : b=1
  · subst b
    simp [Finset.powersetCard_one]
    rw [show (t:ℝ)+2-1=t+1 by ring]
    field_simp
  · have htwo : 2 ≤ b := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le htwo
    rw [Nat.add_comm 2 k] at *
    simpa [show (t:ℝ)+2-1=t+1 by ring] using subset_second_moment z hc t k hT (by omega)

/-- Pair the squared losses for reflected finite populations in the diffuse-location proof. -/
theorem reflection_risk (estimate center u : ℝ) :
    ((estimate-(center-u))^2+(estimate-(center+u))^2)/2 =
      (estimate-center)^2+u^2 := by ring

theorem diffuse_lower {risk variance R : ℝ} (hv : 0 ≤ variance) (hR : 0 ≤ R)
    (h : ∀ A > R, (1-R/A)*variance ≤ risk) : variance ≤ risk := by
  by_contra! hbad
  let A := R+1+R*variance/(variance-risk)
  have hd : 0 < variance-risk := sub_pos.mpr hbad
  have ha : R < A := by dsimp [A]; linarith [div_nonneg (mul_nonneg hR hv) hd.le]
  have ha₀ : 0 < A := hR.trans_lt ha
  have hh := h A ha
  have hb : (variance-risk)*A > R*variance := by
    dsimp [A]
    field_simp
    nlinarith [mul_pos hd (show 0<R+1 by linarith)]
  have he : (1-R/A)*variance * A = variance*A-R*variance := by field_simp
  linarith [mul_le_mul_of_nonneg_right hh ha₀.le]

end AcceleratedGN.Finite
