import AcceleratedGN.Probability

/-! The median-of-means rule chooses the center of a smallest closed ball, centered at
a block estimate, containing a majority. Ties are resolved by a measurable finite selection. -/

namespace AcceleratedGN.Medoid

open Set Finset MeasureTheory ProbabilityTheory

variable {Ω I Y : Type*} [MeasurableSpace Ω]

theorem measurable_minimum [Fintype I] [Nonempty I] (score : I → Ω → ℝ)
    (hm : ∀ i, Measurable (score i)) :
    ∃ idx : Ω → I, (∀ i, MeasurableSet {ω | idx ω=i}) ∧ ∀ ω i, score (idx ω) ω ≤ score i ω := by
  classical
  let e := Fintype.equivFin I
  let enum := fun n : ℕ ↦ e.symm ⟨n%Fintype.card I,Nat.mod_lt _ Fintype.card_pos⟩
  have onto : Function.Surjective enum := by
    intro i
    exact ⟨(e i).val,by simp [enum,Nat.mod_eq_of_lt (e i).isLt]⟩
  let P := fun ω n ↦ ∀ i, score (enum n) ω ≤ score i ω
  have exists_min (ω : Ω) : ∃ n, P ω n := by
    obtain ⟨i,_,hi⟩ := (univ : Finset I).exists_min_image (fun i ↦ score i ω) univ_nonempty
    obtain ⟨n,rfl⟩ := onto i
    exact ⟨n,fun j ↦ hi j (mem_univ _)⟩
  let n := fun ω ↦ Nat.find (exists_min ω)
  have hn : Measurable n := by
    apply measurable_find
    intro n
    change MeasurableSet {ω | ∀ i, score (enum n) ω ≤ score i ω}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hm _) (hm i)
  refine ⟨enum ∘ n,fun i ↦ hn (MeasurableSet.of_discrete : MeasurableSet (enum ⁻¹' {i})),?_⟩
  exact fun ω ↦ Nat.find_spec (exists_min ω)

variable [Fintype I] [DecidableEq I] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

theorem choose_center (n : ℕ) (hall : Fintype.card I=2*n+1) (z : I → Ω → Y)
    (hz : ∀ i, Measurable (z i)) :
    ∃ select : Ω → I, (∀ i, MeasurableSet {ω | select ω=i}) ∧
      (∀ ω (center : Y) (R : ℝ) (good : Finset I), n+1 ≤ good.card →
        (∀ i∈good, dist (z i ω) center ≤ R) → dist (z (select ω) ω) center ≤ 3*R) := by
  classical
  let family := {s : Finset I // s.card=n+1}
  have hle : n+1 ≤ (univ : Finset I).card := by rw [card_univ,hall]; omega
  obtain ⟨s,_,hsc⟩ := Finset.exists_subset_card_eq hle
  let : Nonempty family := ⟨⟨s,hsc⟩⟩
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let score := fun (c : I×family) (ω : Ω) ↦ ⨆ j : c.2.val, dist (z c.1 ω) (z j.val ω)
  have hm (c : I×family) : Measurable (score c) := Measurable.iSup (fun j ↦ (hz _).dist (hz j.val))
  obtain ⟨idx,hidx,hbest⟩ := measurable_minimum score hm
  refine ⟨fun ω ↦ (idx ω).1,fun i ↦ ?_,fun ω center R good hcard hg ↦ ?_⟩
  · have eqs : {ω | (idx ω).1=i}=⋃ c : family, {ω | idx ω=(i,c)} := by
      ext ω
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro h
        exact ⟨(idx ω).2,by rw [← h]⟩
      · rintro ⟨c,h⟩
        exact congrArg Prod.fst h
    rw [eqs]
    exact MeasurableSet.iUnion (fun c ↦ hidx (i,c))
  · obtain ⟨g,hg',hc⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < g.card by omega)
    let cand : I×family := (i,⟨g,hc⟩)
    have hcand : score cand ω ≤ 2*R := by
      let : Nonempty (↑g) := ⟨⟨i,hi⟩⟩
      apply ciSup_le
      intro j
      have h := dist_triangle (z i ω) center (z j.val ω)
      rw [dist_comm center] at h
      linarith [hg i (hg' hi),hg j.val (hg' j.property)]
    let chosen := (idx ω).2.val
    have hchosen : chosen.card=n+1 := (idx ω).2.property
    apply AcceleratedGN.majority_radius (fun i ↦ z i ω) center (idx ω).1 good chosen _ hg
    · intro j hj
      have H : dist (z (idx ω).1 ω) (z j ω) ≤ score (idx ω) ω :=
        le_ciSup (Set.finite_range (fun t : chosen ↦ dist (z (idx ω).1 ω) (z t.val ω))).bddAbove ⟨j,hj⟩
      exact H.trans ((hbest ω cand).trans hcand)
    · omega

theorem odd_tail (n : ℕ) :
    (((2*n+1).choose (n+1):ℕ):ℝ)*(1/8:ℝ)^(n+1) ≤ (2:ℝ)^(-((2*n+1:ℕ):ℝ)/2) := by
  have cnt : (((2*n+1).choose (n+1):ℕ):ℝ) ≤ (2:ℝ)^(2*n+1) := by exact_mod_cast Nat.choose_le_two_pow (2*n+1) (n+1)
  apply (mul_le_mul_of_nonneg_right cnt (by positivity)).trans
  rw [← Real.rpow_natCast (2:ℝ) (2*n+1),← Real.rpow_natCast (1/8:ℝ) (n+1),
    show (1/8:ℝ)=(2:ℝ)^(-(3:ℝ)) by norm_num,← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- Failure of the selected block forces a strict majority of bad independent blocks. -/
theorem median_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (hall : Fintype.card I=2*n+1) (z : I → Ω → Y) (hz : ∀ i, Measurable (z i))
    (center : Y) (R : ℝ) (hind : iIndepSet (fun i ↦ {ω | R < dist (z i ω) center}) μ)
    (htail : ∀ i, μ.real {ω | R < dist (z i ω) center} ≤ 1/8) :
    ∃ est : Ω → Y, Measurable est ∧ μ.real {ω | 3*R < dist (est ω) center} ≤ (2:ℝ)^(-((2*n+1:ℕ):ℝ)/2) := by
  classical
  obtain ⟨idx,hi,hm⟩ := choose_center n hall z hz
  let est := fun ω ↦ z (idx ω) ω
  refine ⟨est,?_,?_⟩
  · intro s hs
    have he : est ⁻¹' s=⋃ i, {ω | idx ω=i} ∩ (z i) ⁻¹' s := by
      ext ω
      simp only [Set.mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨idx ω,rfl,h⟩,fun ⟨i,h,e⟩ ↦ by simpa [est,h] using e⟩
    rw [he]
    exact MeasurableSet.iUnion fun i ↦ (hi i).inter (hz i hs)
  · let bad := fun i ↦ {ω | R < dist (z i ω) center}
    have bound := AcceleratedGN.block_tail μ bad hind htail (n+1)
    rw [hall] at bound
    apply (measureReal_mono (μ := μ) _ (measure_ne_top _ _)).trans (bound.trans (odd_tail n))
    intro ω hω
    let good := (univ : Finset I).filter (fun i ↦ dist (z i ω) center ≤ R)
    have hcard : good.card ≤ n := by
      by_contra! h
      exact (not_lt_of_ge (hm ω center R good h (fun i hi ↦ (mem_filter.mp hi).2))) hω
    have hc : n+1 ≤ goodᶜ.card := by rw [Finset.card_compl,hall]; omega
    obtain ⟨g,hg,hn⟩ := Finset.exists_subset_card_eq hc
    apply mem_iUnion₂.mpr ⟨g,Finset.mem_powersetCard.mpr ⟨subset_univ _,hn⟩,?_⟩
    apply mem_iInter₂.mpr
    intro i hik
    have h := Finset.mem_compl.mp (hg hik)
    exact lt_of_not_ge (fun h' ↦ h (mem_filter.mpr ⟨mem_univ _,h'⟩))

end AcceleratedGN.Medoid
