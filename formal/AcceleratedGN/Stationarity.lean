import AcceleratedGN.Composite

/-! A directional optimality criterion for a penalty whose directional derivative may
be infinite at a boundary point. No differentiability of the outer loss is required. -/

namespace AcceleratedGN.Stationarity

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This formulation of nonnegative lower directional derivative uses all feasible chords.
The quadratic Taylor error disappears after division by the chord parameter. -/
theorem directional {C : Set E} (f m : E → ℝ) {y : E} (hy : y ∈ C)
    (hc : ConvexOn ℝ C m) {L : ℝ} (hL : 0 ≤ L) (he : f y=m y)
    (herr : ∀ w ∈ C, |f w-m w| ≤ L/2*‖w-y‖^2) :
    IsMinOn m C y ↔ ∀ z ∈ C, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (min 1 δ),
      -ε*t ≤ f (y+t • (z-y))-f y := by
  have facts (z : E) (hz : z∈C) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      y+t • (z-y) ∈ C ∧ m (y+t • (z-y)) ≤ (1-t)*m y+t*m z ∧
      |f (y+t • (z-y))-m (y+t • (z-y))| ≤ L/2*‖z-y‖^2*t^2 := by
    have blend : y+t • (z-y)=(1-t) • y+t • z := by module
    have hfeas := hc.1 hy hz (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    have hc' := hc.2 hy hz (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    rw [← blend] at hfeas hc'
    have ha := herr _ hfeas
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1] at ha
    exact ⟨hfeas,hc',by linarith only [ha]⟩
  constructor
  · intro hm z hz ε hε
    let B := L/2*‖z-y‖^2
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨ε/(B+1),by positivity,fun t ht ↦ ?_⟩
    obtain ⟨h1,_,h3⟩ := facts z hz t ⟨ht.1.le,ht.2.trans (min_le_left ..)⟩
    have htδ := (le_div_iff₀ (show 0 < B+1 by positivity)).mp (ht.2.trans (min_le_right ..))
    have hsmall := mul_le_mul_of_nonneg_right htδ ht.1.le
    change |_-_| ≤ B*t^2 at h3
    have hmin := hm h1
    change m y ≤ _ at hmin
    linarith [he,(abs_le.mp h3).1,sq_nonneg t]
  · intro H z hz
    change m y ≤ m z
    by_contra! hn
    let ε := (m y-m z)/3
    let B := L/2*‖z-y‖^2
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,h⟩ := H z hz ε hε
    let t := min (min 1 δ) (ε/(B+1))
    have hpos : 0 < t := lt_min (lt_min (by norm_num) hδ) (by positivity)
    have hyt := h t ⟨hpos,min_le_left ..⟩
    have hstep := facts z hz t ⟨hpos.le,(min_le_left ..).trans (min_le_left ..)⟩
    have htδ := (le_div_iff₀ (show 0 < B+1 by positivity)).mp (min_le_right (min 1 δ) (ε/(B+1)))
    change t*(B+1) ≤ ε at htδ
    have hsmall := mul_le_mul_of_nonneg_right htδ hpos.le
    have h3 := (abs_le.mp hstep.2.2).2
    change _ ≤ B*t^2 at h3
    have ht1 : t*m z=t*m y-3*t*ε := by dsimp [ε]; ring
    nlinarith only [hyt,hstep.2.1,h3,he,hsmall,ht1,mul_pos hε hpos,sq_nonneg t]

end AcceleratedGN.Stationarity
