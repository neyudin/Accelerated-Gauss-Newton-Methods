import AcceleratedGN.FixedOracle
import AcceleratedGN.Geometry
import AcceleratedGN.Weights

/-! From the measured ordinary and auxiliary comparisons to the fixed-curvature rate. -/

namespace AcceleratedGN.FixedRates

open Finset

theorem one_step {fnew fz old best loss gx gs measured aux auxStar modelStar
    a L d e B p q : ℝ}
    (hz : fz ≤ aux+(1-a)*gx+p+q^2/(2*L))
    (hv : aux ≤ auxStar-L*a^2*e)
    (haux : auxStar=measured+a*gs+L*a^2*d)
    (hmeas : measured ≤ modelStar+p+a*q*B)
    (hconv : modelStar ≤ (1-a)*(old-gx)+a*loss)
    (hbest : best=loss+gs) (hkeep : fnew ≤ fz+2*p) :
    fnew-best ≤ (1-a)*(old-best)+L*a^2*(d-e)+(4*p+q^2/(2*L))+a*q*B := by
  subst best auxStar
  linarith

/-- Automates the summation without presupposing either of the two error factors. -/
theorem accumulated (gap d : ℕ → ℝ) {L val slope : ℝ}
    (hL : 0 ≤ L) (hv : 0 ≤ val) (hs : 0 ≤ slope)
    (hg : ∀ k, 0 ≤ gap k) (hd : ∀ k, 0 ≤ d k)
    (h : ∀ k : ℕ, let a := 2/((k:ℝ)+2)
      gap (k+1) ≤ (1-a)*gap k+L*a^2*(d k-d (k+1))+val+a*slope)
    {N : ℕ} (hN : 0 < N) :
    gap N ≤ 4*L*d 0/((N:ℝ)+1)^2 + ((N:ℝ)+3)/3*val + 9/8*slope := by
  let w := fun k : ℕ ↦ ((k:ℝ)+2)^2/4
  let a := fun k : ℕ ↦ 2/((k:ℝ)+2)
  have reciprocal (k : ℕ) : w k*(a k)^2=1 := by dsimp [w,a]; field_simp; norm_num
  have scaled (k : ℕ) : w k*gap (k+1)+L*d (k+1) ≤
      w k*(1-a k)*gap k+L*d k+w k*val+w k*a k*slope := by
    have H := mul_le_mul_of_nonneg_left (h k) (show 0 ≤ w k by dsimp [w]; positivity)
    change _ ≤ w k*((1-a k)*gap k+L*(a k)^2*(d k-d (k+1))+val+a k*slope) at H
    have e : w k*(L*(a k)^2*(d k-d (k+1)))=L*(d k-d (k+1)) := by
      calc _ = L*(w k*(a k)^2)*(d k-d (k+1)) := by ring
           _ = _ := by rw [reciprocal]; ring
    linarith only [H,e]
  have acc (k : ℕ) : w k*gap (k+1)+L*d (k+1) ≤ L*d 0+
      (∑ i ∈ range (k+1), w i)*val+(∑ i ∈ range (k+1), w i*a i)*slope := by
    induction k with
    | zero => simpa [w,a] using scaled 0
    | succ k ih =>
      have mono := mul_le_mul_of_nonneg_right (AcceleratedGN.weight_step k) (hg (k+1))
      have ha : 2/((k:ℝ)+3)=a (k+1) := by dsimp [a]; push_cast; ring
      rw [ha] at mono
      change (1-a (k+1))*w (k+1)*gap (k+1) ≤ w k*gap (k+1) at mono
      rw [Finset.sum_range_succ (f := w) (n := k+1),
        Finset.sum_range_succ (f := fun i ↦ w i*a i) (n := k+1)]
      linarith only [ih,scaled (k+1),mono]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  let A := 4/(((k+1:ℕ):ℝ)+1)^2
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have identity : A*w k=1 := by dsimp [A,w]; push_cast; field_simp; ring
  have hv' := mul_le_mul_of_nonneg_right (AcceleratedGN.Weights.value_factor (k+1)) hv
  have hs' := mul_le_mul_of_nonneg_right (AcceleratedGN.Weights.slope_factor (k+1)) hs
  change A*(∑ i ∈ range (k+1), w i)*val ≤ _ at hv'
  change A*(∑ i ∈ range (k+1), w i*a i)*slope ≤ _ at hs'
  have H := mul_le_mul_of_nonneg_left (acc k) ha
  have hd' := mul_nonneg ha (mul_nonneg hL (hd (k+1)))
  have h1 : A*(w k*gap (k+1))=gap (k+1) := by rw [← mul_assoc,identity,one_mul]
  have h2 : A*(L*d 0)=4*L*d 0/(((k+1:ℕ):ℝ)+1)^2 := by dsimp [A]; ring
  linarith only [H,hd',h1,h2,hv',hs']

end AcceleratedGN.FixedRates
