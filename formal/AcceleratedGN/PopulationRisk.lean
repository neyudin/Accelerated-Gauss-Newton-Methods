import AcceleratedGN.PopulationPrior
import AcceleratedGN.Exchangeable

/-! The minimax lower bound for the observation of a fixed prefix under the spherical
prior, with an independent random seed. Exchangeable.reveals gives the same joint law
for prefix-adaptive sampling without replacement. -/

namespace AcceleratedGN.PopulationRisk

open Set Finset MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace U]

/-- A fresh index depending only on the seed and the revealed prefix preserves the
spherical prior together with the seed. The population location can be held fixed
throughout the choice of all indices. -/
theorem reveal {n : ℕ} (ν : Measure U) [SFinite ν] (r : ℝ) (k : Fin n)
    (j : PopulationPrior.centered (Fin n) × U → Fin n) (mj : Measurable j)
    (fresh : ∀ w, k ≤ j w)
    (past : ∀ (x y : PopulationPrior.centered (Fin n)) (s : U),
      (∀ i < k, x.val i=y.val i) → j (x,s)=j (y,s)) :
    MeasurePreserving (fun w ↦ (PopulationPrior.reorder (Equiv.swap k (j w)) w.1,w.2))
      ((Spherical.law r).prod ν) ((Spherical.law r).prod ν) := by
  let T := fun (i : Fin n) (w : PopulationPrior.centered (Fin n) × U) ↦
    (PopulationPrior.reorder (Equiv.swap k i) w.1,w.2)
  apply Exchangeable.select_preserves _ j T (fun i ↦ mj (measurableSet_singleton i))
  · intro i
    exact (PopulationPrior.exchangeable (Equiv.swap k i) r).prod (MeasurePreserving.id ν)
  · intro i w
    by_cases hi : k ≤ i
    · have h := past (T i w).1 w.1 w.2 (fun l hl ↦ by
        change w.1.val (Equiv.swap k i l)=w.1.val l
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hl) (ne_of_lt (hl.trans_le hi))])
      change j ((T i w).1,w.2)=i ↔ j (w.1,w.2)=i
      rw [h]
    · exact ⟨fun he ↦ (hi (he ▸ fresh (T i w))).elim,fun he ↦ (hi (he ▸ fresh w)).elim⟩

/-- The ordered population after the adaptive sampling procedure is represented by
its successive coordinate swaps. The preceding lemma and Exchangeable.reveals supply
the preservation hypothesis for any measurable fresh-prefix design. -/
theorem lower (S : Finset ι) (hS : S.Nonempty) (hT : 2 ≤ Fintype.card ι) (hlt : S.card < Fintype.card ι)
    (ν : Measure U) [IsProbabilityMeasure ν] (estimate : U × (S → ℝ) → ℝ) (hmeas : Measurable estimate)
    {σ risk : ℝ} (hσ : 0 ≤ σ) (hrisk : 0 ≤ risk)
    (sample : ℝ → PopulationPrior.centered ι × U → PopulationPrior.centered ι × U)
    (design : ∀ θ, MeasurePreserving (sample θ)
      ((Spherical.law (Real.sqrt (Fintype.card ι)*σ)).prod ν)
      ((Spherical.law (Real.sqrt (Fintype.card ι)*σ)).prod ν))
    (uniform : ∀ (θ : ℝ) (d : PopulationPrior.centered ι), ‖d‖ ≤ Real.sqrt (Fintype.card ι)*σ →
      (∫⁻ seed, ENNReal.ofReal ((estimate ((sample θ (d,seed)).2,fun i : S ↦ θ+(sample θ (d,seed)).1.val i)-θ)^2) ∂ν) ≤ ENNReal.ofReal risk) :
    σ^2*((Fintype.card ι:ℝ)-S.card)/(S.card*((Fintype.card ι:ℝ)-1)) ≤ risk := by
  let X := PopulationPrior.centered ι
  let r := Real.sqrt (Fintype.card ι)*σ
  let μ : Measure X := Spherical.law r
  let v := PopulationPrior.q S hS
  let u := fun x : X ↦ ⟪v,x⟫
  let R := ‖v‖*r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hR : 0 ≤ R := mul_nonneg (norm_nonneg _) hr
  have hu : Measurable u := (continuous_const.inner continuous_id).measurable
  let m := Module.finrank ℝ X
  have hm : m=Fintype.card ι-1 := PopulationPrior.dimension
  let : NeZero m := ⟨by omega⟩
  have hnorm : ∀ᵐ x ∂μ, ‖x‖=r := Spherical.norm_ae (stdOrthonormalBasis ℝ X) hr
  have bound : ∀ᵐ x ∂μ, |u x| ≤ R := by
    filter_upwards [hnorm] with x hx
    simpa only [u,R,← hx] using abs_real_inner_le_norm v x
  let VR := σ^2*((Fintype.card ι:ℝ)-S.card)/(S.card*((Fintype.card ι:ℝ)-1))
  have hVR : 0 ≤ VR := by
    have ht : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
    have hs : (S.card:ℝ) ≤ Fintype.card ι := by exact_mod_cast hlt.le
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht))
  have int : Integrable (fun x ↦ (u x)^2) μ := by
    apply Integrable.mono' (integrable_const (R^2)) (hu.pow_const 2).aestronglyMeasurable
    filter_upwards [bound] with x hx
    simpa [Real.norm_eq_abs,sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).2 hx
  have var : (∫⁻ x, ENNReal.ofReal ((u x)^2) ∂μ)=ENNReal.ofReal VR := by
    rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun x ↦ sq_nonneg _)]
    exact congrArg ENNReal.ofReal (PopulationPrior.moment S hS hT hσ)
  let D := (ℝ ∙ v)ᗮ.reflection
  let T := D.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl U)
  have pres : MeasurePreserving T (μ.prod ν) (μ.prod ν) :=
    (Spherical.invariant r D).prod (MeasurePreserving.id ν)
  have first : MeasurePreserving (Prod.fst : X×U → X) (μ.prod ν) μ := measurePreserving_fst
  let h := fun (w : X×U) (y : ℝ) ↦ estimate (w.2,fun i : S ↦ y+w.1.val i-u w.1)
  have coords (i : S) : Measurable (fun x : X ↦ x.val i.val) := by
    change Measurable (fun x : PopulationPrior.centered ι ↦ x.val i.val)
    fun_prop
  have hobs : Measurable (Function.uncurry h) := hmeas.comp (measurable_fst.snd.prodMk
    (Measurable.of_eval fun i ↦ (measurable_snd.add ((coords i).comp measurable_fst.fst)).sub (hu.comp measurable_fst.fst)))
  apply LocationRisk.minimax_lower (μ.prod ν) T pres (fun p ↦ u p.1) h (hu.comp measurable_fst) hobs _ _ hR hrisk hVR _
  · have h := first.lintegral_comp (ENNReal.measurable_ofReal.comp (hu.pow_const 2))
    exact h.trans var
  · intro θ
    let loss := fun w : X×U ↦ ENNReal.ofReal ((estimate (w.2,fun i : S ↦ θ+w.1.val i)-θ)^2)
    have hloss : Measurable loss := by
      have H : Measurable (fun w : X×U ↦ estimate (w.2,fun i : S ↦ θ+w.1.val i)) := hmeas.comp (measurable_snd.prodMk (Measurable.of_eval fun i ↦ measurable_const.add ((coords i).comp measurable_fst)))
      exact ENNReal.measurable_ofReal.comp ((H.sub measurable_const).pow_const 2)
    have eq (w : X×U) : h w (θ+u w.1)=estimate (w.2,fun i : S ↦ θ+w.1.val i) := by
      dsimp [h]; congr 2; funext i; ring
    simp_rw [eq]
    change (∫⁻ w, loss w ∂μ.prod ν) ≤ _
    rw [← (design θ).lintegral_comp hloss]
    change (∫⁻ w, (loss ∘ sample θ) w ∂μ.prod ν) ≤ _
    rw [lintegral_prod _ (hloss.comp (design θ).measurable).aemeasurable]
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal risk ∂μ := lintegral_mono_ae
        (hnorm.mono fun x hx ↦ uniform θ x hx.le)
      _ = _ := by simp
  · intro w
    exact (Spherical.reflected_coordinates v 0 w.1 (by simp)).1
  · intro w y
    dsimp only [h]
    congr 2
    funext i
    have H := (PopulationPrior.contrasts S hS hlt w.1 i.val i.property).2
    change y+(D w.1).val i-u (D w.1)=y+w.1.val i-u w.1
    change (D w.1).val i-u (D w.1)=w.1.val i-u w.1 at H
    linarith
  · exact first.quasiMeasurePreserving.ae bound

/-- Conditional on a design seed, the all-zero path inspects a fixed set. A uniformly
hidden entry is missed with exactly the fraction of indices outside that set. -/
theorem hidden_miss [MeasurableSpace ι] [MeasurableSingletonClass ι] (seen : Finset ι) :
    (PMF.uniformOfFintype ι).toMeasure.real (↑(seenᶜ) : Set ι)=1-seen.card/(Fintype.card ι:ℝ) := by
  rw [Measure.real,PMF.toMeasure_uniformOfFintype_apply _ (seenᶜ.measurableSet)]
  have he : Fintype.card (↑(seenᶜ) : Set ι)=seenᶜ.card := by rw [← Set.toFinset_card]; simp
  rw [he,Finset.card_compl,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    Nat.cast_sub seen.card_le_univ]
  have hT : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- A common all-zero transcript forces an error on one of the pairs at a radius
strictly below half their separation. -/
theorem hidden_test {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (miss : Set Ω) (z0 z1 : Ω → ℝ) {m radius δ : ℝ} (hr : 2*radius < m)
    (shared : ∀ ω∈miss, z0 ω=z1 ω) (good0 : μ.real {ω | radius < |z0 ω|} ≤ δ)
    (good1 : μ.real {ω | radius < |z1 ω-m|} ≤ δ) : μ.real miss ≤ 2*δ := by
  have sub : miss ⊆ {ω | radius < |z0 ω|} ∪ {ω | radius < |z1 ω-m|} := by
    intro ω hω
    by_contra! hf
    have a : |z0 ω| ≤ radius := le_of_not_gt fun h ↦ hf (Or.inl h)
    have b : |z1 ω-m| ≤ radius := le_of_not_gt fun h ↦ hf (Or.inr h)
    rw [shared ω hω] at a
    linarith [(abs_le.mp a).2,(abs_le.mp b).1]
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (by linarith))

end AcceleratedGN.PopulationRisk
