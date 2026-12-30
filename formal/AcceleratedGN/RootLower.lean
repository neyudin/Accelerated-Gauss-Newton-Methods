import AcceleratedGN.RootSampling

/-! Heavy-tail lower bound at a root, including the endpoint of the two-point test. -/

namespace AcceleratedGN.RootLower

open Real Set Filter Topology MeasureTheory ProbabilityTheory

theorem parameter {a σ t : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hsmall : a ≤ σ/2) (ht : 1 < t) :
    let p := t/(t-1)
    let mass := (1/2:ℝ)*(2*a/σ)^p
    0 < mass ∧ mass ≤ 1/2 ∧ 2*a^t*mass^(1-t)=σ^t ∧ 1/(2*mass)=(σ/(2*a))^p := by
  let p := t/(t-1)
  let b := 2*a/σ
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := (div_le_iff₀ hσ).2 (by linarith)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have pe : p*(1-t) = -t := by dsimp [p]; field_simp [show t-1 ≠ 0 by linarith]; ring
  have hbase := Real.rpow_le_one hb.le hb1 hp.le
  change 0 < 1/2*b^p ∧ 1/2*b^p ≤ 1/2 ∧ 2*a^t*(1/2*b^p)^(1-t)=σ^t ∧ 1/(2*(1/2*b^p))=(σ/(2*a))^p
  refine ⟨by positivity,by linarith,?_,?_⟩
  · rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hb.le p),← Real.rpow_mul hb.le,pe,
      Real.rpow_neg hb.le,show (1/2:ℝ)=(2:ℝ)⁻¹ by ring,Real.inv_rpow (by norm_num),
      show 1-t= -(t-1) by ring,Real.rpow_neg (by norm_num),inv_inv]
    have he : (2:ℝ)*2^(t-1) = 2^t := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_add (by norm_num),show 1+(t-1)=t by ring]
    dsimp [b]
    rw [Real.div_rpow (by positivity) hσ.le,Real.mul_rpow (by norm_num) ha.le]
    have ha' := (Real.rpow_pos_of_pos ha t).ne'
    have h2 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) t).ne'
    field_simp
    exact he
  · rw [show 2*(1/2*b^p)=b^p by ring,one_div,← Real.inv_rpow hb.le]
    congr 1
    dsimp [b]; rw [inv_div]

/-- Coupling the two noisy affine systems on the same Bernoulli draws includes any
independent random seed in Ω. On an all-zero transcript the two output points coincide. -/
theorem affine_test {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (miss : ι → Set Ω) (hind : iIndepSet miss μ)
    {mass a ε k δ : ℝ} (hmiss : ∀ i, μ.real (miss i)=1-mass) (hk : 0 < k) (ha : ε < a)
    (xp xm : Ω → ℝ) (same : ∀ ω ∈ ⋂ i, miss i, xp ω=xm ω)
    (hplus : μ.real {ω | ε < |k*xp ω-a|} ≤ δ) (hminus : μ.real {ω | ε < |k*xm ω+a|} ≤ δ) :
    (1-mass)^Fintype.card ι/2 ≤ δ := by
  have sub : (⋂ i, miss i) ⊆ {ω | ε < |k*xp ω-a|} ∪ {ω | ε < |k*xm ω+a|} := by
    intro ω hω
    by_cases h : ε < |k*xp ω-a|
    · exact Or.inl h
    · apply Or.inr
      change ε < |k*xm ω+a|
      by_contra! hbad
      have hp := (RootSampling.affine_root_decision (x := xp ω) hk ha).1 (le_of_not_gt h)
      have hm := (RootSampling.affine_root_decision (x := xm ω) hk ha).2 hbad
      rw [same ω hω] at hp
      linarith
  have H := (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add hplus hminus))
  rw [AcceleratedGN.Rates.common_transcript μ miss hind hmiss] at H
  linarith

theorem lower_bound {ε σ t δ : ℝ} (hε : 0 < ε) (hσ : ε < σ/2)
    (ht : 1 < t) (hδ : 0 < δ) (n : ℕ)
    (h : ∀ a ∈ Ioc ε (σ/2), let mass := (1/2:ℝ)*(2*a/σ)^(t/(t-1)); (1-mass)^n/2 ≤ δ) :
    (σ/(2*ε))^(t/(t-1))*Real.log (1/(2*δ)) ≤ n := by
  let p := t/(t-1)
  let f := fun a : ℝ ↦ (σ/(2*a))^p*Real.log (1/(2*δ))
  have H (a : ℝ) (ha : a ∈ Ioc ε (σ/2)) : f a ≤ n := by
    have hpos := hε.trans ha.1
    have P := parameter hpos (show 0 < σ by linarith) ha.2 ht
    have bound := AcceleratedGN.Rates.rare_count P.1 P.2.1 hδ n (h a ha)
    dsimp [f,p]
    rw [← P.2.2.2]
    simpa only [div_eq_inv_mul,mul_one] using bound
  have hf : ContinuousAt f ε := by
    dsimp [f]
    fun_prop (disch := positivity)
  have hup : Iic (σ/2) ∈ 𝓝[>] ε := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hσ)
  have he : ∀ᶠ a in 𝓝[>] ε, a ∈ Ioc ε (σ/2) :=
    by
      filter_upwards [self_mem_nhdsWithin (a := ε) (s := Ioi ε),
        hup] with a ha hb
      exact ⟨ha,hb⟩
  exact le_of_tendsto hf.continuousWithinAt (he.mono H)

end AcceleratedGN.RootLower
