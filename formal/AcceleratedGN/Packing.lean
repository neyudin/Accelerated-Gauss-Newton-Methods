import Mathlib

/-! A quarter-net of the Euclidean unit sphere with at most nine to the dimension points. -/

namespace AcceleratedGN.Packing

open MeasureTheory MeasureTheory.Measure Metric Set Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem packing_card (μ : Measure E) [IsAddHaarMeasure μ] (s : Finset E)
    (hunit : ∀ x ∈ s, ‖x‖=1)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1/4 < dist x y) :
    s.card ≤ 9 ^ finrank ℝ E := by
  classical
  let small := ball (0:E) (1/8)
  have hpos : 0 < μ.real small := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos μ _ (by norm_num)).ne'
    · exact measure_ball_lt_top.ne
  have hdis : PairwiseDisjoint (s:Set E) (fun x ↦ ball x (1/8:ℝ)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr (fun z hzx hzy ↦ ?_)
    have h1 := Metric.mem_ball.mp hzx
    have h2 := Metric.mem_ball.mp hzy
    rw [dist_comm z x] at h1
    linarith [dist_triangle x z y, hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x (1/8:ℝ)) ⊆ ball (0:E) (9/8) := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
    apply Metric.mem_ball.mpr
    have ht := dist_triangle z x 0
    simp only [dist_zero_right, hunit x hx] at ht
    rw [dist_zero_right]
    linarith [Metric.mem_ball.mp hz]
  have hsmall (x : E) : μ.real (ball x (1/8:ℝ))=μ.real small := addHaar_real_ball_center μ x _
  have hbig : μ.real (ball (0:E) (9/8:ℝ))=(9:ℝ)^(finrank ℝ E)*μ.real small := by
    have h := congrArg ENNReal.toReal (addHaar_ball_mul_of_pos μ (0:E) (by norm_num : 0 < (9:ℝ)) (1/8))
    simpa [measureReal_def,small,div_eq_mul_inv,ENNReal.toReal_ofReal (show 0 ≤ (9:ℝ)^finrank ℝ E by positivity),
      show (9:ℝ)*(1/8)=9/8 by norm_num] using h
  have hvol := measureReal_mono (μ := μ) hsub (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hdis (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),hbig] at hvol
  simp only [hsmall,Finset.sum_const,nsmul_eq_mul] at hvol
  exact_mod_cast (le_of_mul_le_mul_right hvol hpos)

theorem quarter_net (μ : Measure E) [IsAddHaarMeasure μ] :
    ∃ s : Finset E, s.card ≤ 9^finrank ℝ E ∧ (∀ x ∈ s, ‖x‖=1) ∧
      ∀ x : E, ‖x‖=1 → ∃ y ∈ s, dist x y ≤ 1/4 := by
  classical
  by_contra hno
  have hex (n : ℕ) : ∃ s : Finset E, s.card=n ∧ (∀ x ∈ s, ‖x‖=1) ∧
      ∀ x ∈ s, ∀ y ∈ s, x≠y → 1/4 < dist x y := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hu,hsep⟩ := ih
      have hbad : ¬ ∀ x : E, ‖x‖=1 → ∃ y ∈ s, dist x y ≤ 1/4 :=
        fun h ↦ hno ⟨s,packing_card μ s hu hsep,hu,h⟩
      push Not at hbad
      obtain ⟨x,hx,hd⟩ := hbad
      have hnot : x ∉ s := by intro h; have hbad := hd x h; norm_num at hbad
      refine ⟨insert x s, by rw [Finset.card_insert_of_notMem hnot,hs],?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        · exact hu y hy
      · intro y hy z hz hyz
        obtain hey | hys := Finset.mem_insert.mp hy
        · subst y
          exact hd z ((Finset.mem_insert.mp hz).resolve_left (Ne.symm hyz))
        · obtain hez | hzs := Finset.mem_insert.mp hz
          · subst z; rw [dist_comm]; exact hd y hys
          · exact hsep y hys z hzs hyz
  obtain ⟨s,hs,hu,hsep⟩ := hex (9^finrank ℝ E + 1)
  have h := packing_card μ s hu hsep
  omega

end AcceleratedGN.Packing
