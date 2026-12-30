import AcceleratedGN.Models
import Mathlib

/-! Statistical reductions, sketch error and testing barriers. -/

namespace AcceleratedGN

open Finset
open scoped RealInnerProductSpace

section Sketch
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem decoded_error (P : Y →L[ℝ] Y) (r rh : Y) :
    ‖P rh - r‖ ≤ ‖P r - r‖ + ‖P‖*‖rh-r‖ := by
  calc
    _ = ‖(P r - r) + P (rh-r)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_refl _) (P.le_opNorm _))

theorem embedded_error (raw pert sketched : ℝ) {e η : ℝ} (hη : 0 ≤ η)
    (hpert : |pert-raw| ≤ e) (hsk : |sketched-pert| ≤ η*pert) :
    |sketched-raw| ≤ (1+η)*e + η*raw := by
  have h := (abs_le.mp hpert).2
  calc
    _ = |(sketched-pert)+(pert-raw)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hsk hpert)
    _ ≤ _ := by nlinarith [mul_nonneg hη (show 0 ≤ e-(pert-raw) by linarith)]

omit [NormedSpace ℝ Y] in
theorem relative_observed (r rh : Y) {α η : ℝ} (hη : 0 ≤ η) (hlt : η < 1)
    (h : ‖rh-r‖ ≤ α+η*‖r‖) : ‖rh-r‖ ≤ (α+η*‖rh‖)/(1-η) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  have htri := norm_add_le (r-rh) rh
  rw [sub_add_cancel, norm_sub_rev] at htri
  nlinarith [mul_nonneg hη (sub_nonneg.mpr htri)]
end Sketch

section Bounds
theorem finite_population_variance {T b σ : ℝ} (hT : 1 < T) (hb : 0 < b) :
    (b/T*(T*σ) + b*(b-1)/(T*(T-1))*(-(T*σ)))/b^2 = (T-b)/(b*(T-1))*σ := by
  have ht : T ≠ 0 := by linarith
  have ht' : T-1 ≠ 0 := by linarith
  field_simp
  ring

theorem off_diagonal_sum {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (z : ι → Y) (hc : ∑ i, z i = 0) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪z i,z j⟫ = - ∑ i, ‖z i‖^2 := by
  have row (i : ι) : (∑ j ∈ Finset.univ.erase i, ⟪z i,z j⟫) = -‖z i‖^2 := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset ι))
      (fun j ↦ ⟪z i,z j⟫) (Finset.mem_univ i)
    have hz : (∑ j, ⟪z i,z j⟫) = 0 := by rw [← inner_sum, hc, inner_zero_right]
    rw [hz, real_inner_self_eq_norm_sq] at h
    linarith
  simp_rw [row]
  exact Finset.sum_neg_distrib _

/-- If the selected block has a majority of neighbors of radius 2R, and a majority
of blocks are accurate, its error is at most 3R. -/
theorem majority_radius {ι Y : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace Y]
    (z : ι → Y) (center : Y) (selected : ι) (good close : Finset ι) {R : ℝ}
    (hcount : Fintype.card ι < good.card + close.card)
    (hgood : ∀ i ∈ good, dist (z i) center ≤ R)
    (hclose : ∀ i ∈ close, dist (z selected) (z i) ≤ 2*R) :
    dist (z selected) center ≤ 3*R := by
  have hn := Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ good)
    (Finset.subset_univ close) (by simpa using hcount)
  obtain ⟨i, hi⟩ := hn
  obtain ⟨hg,hh⟩ := Finset.mem_inter.mp hi
  linarith [dist_triangle (z selected) (z i) center, hgood i hg, hclose i hh]

theorem miss_risk {p ePos eNeg : ℝ} (h : p ≤ ePos + eNeg) : p/2 ≤ max ePos eNeg := by
  linarith [le_max_left ePos eNeg, le_max_right ePos eNeg]

theorem finite_hidden_index {T b δ : ℝ} (hT : 0 < T)
    (h : (1-b/T)/2 ≤ δ) : T*(1-2*δ) ≤ b := by
  have he := mul_le_mul_of_nonneg_right h hT.le
  field_simp at he
  nlinarith

theorem separated_roots (x d : ℝ) : d ≤ max |x-d| |x+d| := by
  rcases le_total x 0 with h | h
  · exact le_trans (by linarith [neg_abs_le (x-d)]) (le_max_left ..)
  · exact le_trans (by linarith [le_abs_self (x+d)]) (le_max_right ..)

theorem affine_barrier (x d s M : ℝ) (hM : 0 ≤ M) (hs : s = M*d) :
    s ≤ max (min s (M*|x-d|)) (min s (M*|x+d|)) := by
  have h := mul_le_mul_of_nonneg_left (separated_roots x d) hM
  rw [mul_max_of_nonneg _ _ hM, ← hs] at h
  grind

theorem rare_mean (a p : ℝ) (hp : p ≠ 0) : p*(a/p)+(1-p)*0 = a := by field_simp; ring

theorem expected_failure_transfer {δ K bound good bad : ℝ} (hδ : 0 ≤ δ)
    (h1 : δ ≤ 1) (hg : good ≤ bound) (hb : bad ≤ K) (hbound : 0 ≤ bound) :
    (1-δ)*good + δ*bad ≤ bound + δ*K := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hg),
    mul_nonneg hδ (sub_nonneg.mpr hb), mul_nonneg hδ hbound]

end Bounds
end AcceleratedGN
