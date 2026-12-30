import AcceleratedGN.Runs
import AcceleratedGN.Potential
import AcceleratedGN.Weights

/-! The ordinary and auxiliary subproblems as functions on the effective domain.
The comparison proof retains actual distances, so exact minorization needs no radius bound. -/

namespace AcceleratedGN.AcceleratedStep

open Finset Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem comparison {C : Set E} (Φ g loss : E → ℝ) {x v best next vnew : E}
    {a H M r ρ p q error ξ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hHM : H ≤ M)
    (hx : x∈C) (hb : best∈C) (hg : ConvexOn ℝ C g)
    (ordinary : ∀ w∈C, Φ next+g next ≤ loss w+g w+H/2*‖w-AcceleratedGN.blend a x v‖^2+error)
    (auxiliary : AcceleratedGN.Solves C (fun w ↦ loss (AcceleratedGN.blend a x w)+a*g w+
      M*a^2/2*‖w-v‖^2) (M*a^2) ξ vnew)
    (pair : ∀ w∈C, loss w ≤ Φ w+r/2*‖w-AcceleratedGN.blend a x v‖^2+p+
      q*‖w-AcceleratedGN.blend a x v‖)
    (chord : Φ (AcceleratedGN.blend a x best) ≤ (1-a)*Φ x+a*Φ best+ρ/2*a*(1-a)*‖x-best‖^2) :
    (Φ next+g next)-(Φ best+g best)+M*a^2/2*‖best-vnew‖^2 ≤
      (1-a)*((Φ x+g x)-(Φ best+g best))+M*a^2/2*‖best-v‖^2+
      r/2*a^2*‖best-v‖^2+ρ/2*a*(1-a)*‖x-best‖^2+error+ξ+p+a*q*‖best-v‖ := by
  have mem (w : E) (hw : w∈C) : AcceleratedGN.blend a x w ∈ C :=
    hg.1 hx hw (sub_nonneg.mpr ha1) ha (by ring)
  have ho := ordinary _ (mem _ auxiliary.1)
  have hp := pair _ (mem _ hb)
  rw [AcceleratedGN.blend_difference,norm_smul,Real.norm_of_nonneg ha] at ho hp
  have haux := auxiliary.2 best hb
  dsimp at haux
  have hconv := hg.2 hx auxiliary.1 (sub_nonneg.mpr ha1) ha (show 1-a+a=1 by ring)
  change g (AcceleratedGN.blend a x vnew) ≤ (1-a)*g x+a*g vnew at hconv
  have hm := mul_le_mul_of_nonneg_right hHM (mul_nonneg (sq_nonneg a) (sq_nonneg ‖vnew-v‖))
  linarith only [ho,hp,haux,hconv,chord,hm]

/-- Normalization of any accepted sequence, including nonconstant backtracked curvatures. -/
theorem weighted (gap d M e : ℕ → ℝ) (hg : ∀ k, 0 ≤ gap k) (hd : ∀ k, 0 ≤ d k)
    (hM : ∀ k, 0 < M k) (hmono : Monotone M)
    (step : ∀ k : ℕ, let a := 2/((k:ℝ)+2)
      gap (k+1)+M k*a^2/2*d (k+1) ≤ (1-a)*gap k+M k*a^2/2*d k+e k) (n : ℕ) :
    AcceleratedGN.weight n*gap (n+1)/M n ≤
      d 0/2+∑ k∈range (n+1), AcceleratedGN.weight k*e k/M k := by
  apply AcceleratedGN.accelerated_rate gap d M e hg hd hM hmono _ _ n
  · simpa using step 0
  · intro k
    let a := 2/((k:ℝ)+3)
    let w := AcceleratedGN.weight (k+1)
    have he : w*a^2=1 := by dsimp [w,a,AcceleratedGN.weight]; push_cast; field_simp; ring
    have hstep := step (k+1)
    have ha : 2/(((k+1:ℕ):ℝ)+2)=a := by dsimp [a]; push_cast; ring
    dsimp only at hstep
    rw [ha] at hstep
    have h := mul_le_mul_of_nonneg_left hstep (show 0 ≤ w by dsimp [w,AcceleratedGN.weight]; positivity)
    have cancel (j : ℕ) : w*(M (k+1)*a^2/2*d j)=M (k+1)/2*d j := by
      calc _ = (w*a^2)*(M (k+1)/2*d j) := by ring
           _ = _ := by rw [he,one_mul]
    change w*gap (k+2)+M (k+1)/2*d (k+2) ≤ ((1-a)*w)*gap (k+1)+M (k+1)/2*d (k+1)+w*e (k+1)
    linarith only [h,cancel (k+1),cancel (k+2)]

/-- Exact minorizing models give the accelerated bound for every N≥1 without a bounded domain. -/
theorem minorizing_rate (gap d M : ℕ → ℝ) (hg : ∀ k, 0 ≤ gap k) (hd : ∀ k, 0 ≤ d k)
    (hM : ∀ k, 0 < M k) (hmono : Monotone M)
    (step : ∀ k : ℕ, let a := 2/((k:ℝ)+2)
      gap (k+1)+M k*a^2/2*d (k+1) ≤ (1-a)*gap k+M k*a^2/2*d k) (n : ℕ) :
    gap (n+1) ≤ 2*M n*d 0/((n:ℝ)+2)^2 := by
  have H := weighted gap d M (fun _ ↦ 0) hg hd hM hmono (by simpa using step) n
  simp only [mul_zero,zero_div,sum_const_zero,add_zero] at H
  have h := (div_le_iff₀ (hM n)).1 H
  apply (le_div_iff₀ (by positivity)).2
  dsimp [AcceleratedGN.weight] at h
  linarith

/-- The pair and weak-convexity terms for a bounded domain. The parameters are the
respective curvatures times the squared diameter. -/
theorem bounded_rate (gap d M : ℕ → ℝ) {pair chord : ℝ} (hp : 0 ≤ pair) (hc : 0 ≤ chord)
    (hg : ∀ k, 0 ≤ gap k) (hd : ∀ k, 0 ≤ d k) (hM : ∀ k, 0 < M k) (hmono : Monotone M)
    (step : ∀ k : ℕ, let a := 2/((k:ℝ)+2)
      gap (k+1)+M k*a^2/2*d (k+1) ≤ (1-a)*gap k+M k*a^2/2*d k+
        (a^2*pair/2+a*(1-a)*chord/2)) (n : ℕ) :
    gap (n+1) ≤ 2*M n*d 0/((n:ℝ)+2)^2+M n/M 0*(2*pair/((n:ℝ)+2)+chord/2) := by
  let a := fun k : ℕ ↦ 2/((k:ℝ)+2)
  let e := fun k ↦ (a k)^2*pair/2+a k*(1-a k)*chord/2
  have H := weighted gap d M e hg hd hM hmono step n
  have prod_weight (k : ℕ) : AcceleratedGN.weight k*e k = pair/2+((k:ℝ)/2)*(chord/2) := by
    dsimp [AcceleratedGN.weight,e,a]
    field_simp
    ring
  have hsum := Finset.sum_le_sum (s := range (n+1)) (fun k _ ↦
    div_le_div_of_nonneg_left (show 0 ≤ AcceleratedGN.weight k*e k by rw [prod_weight]; positivity)
      (hM 0) (hmono (Nat.zero_le k)))
  simp_rw [prod_weight] at hsum
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,
    AcceleratedGN.Weights.chord_sum_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  simp_rw [prod_weight] at H
  have h := (div_le_iff₀ (hM n)).mp (H.trans (add_le_add (le_rfl : d 0/2 ≤ d 0/2) hsum))
  let t := (n:ℝ)+2
  have ht : 0 < t := by dsimp [t]; positivity
  change t^2/4*gap (n+1) ≤ _ at h
  push_cast at h
  change gap (n+1) ≤ 2*M n*d 0/t^2+M n/M 0*(2*pair/t+chord/2)
  have eq : 2*M n*d 0/t^2+M n/M 0*(2*pair/t+chord/2) =
      (2*M n*d 0+M n/M 0*(2*pair*t+t^2*chord/2))/t^2 := by field_simp
  rw [eq]
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  let Q := ((n:ℝ)+1)*(pair/2)+((n:ℝ)+1)*((n:ℝ)+1-1)/4*(chord/2)
  change t^2/4*gap (n+1) ≤ (d 0/2+Q/M 0)*M n at h
  calc
    _ ≤ 4*(d 0/2+Q/M 0)*M n := by linarith only [h]
    _ = 2*M n*d 0+M n/M 0*(4*Q) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (hM n).le (hM 0).le)
      dsimp [Q,t]
      linarith only [hp,hc,mul_nonneg hc (Nat.cast_nonneg n)]

end AcceleratedGN.AcceleratedStep
