import Mathlib

/-! Adaptive inspection of a fresh coordinate in an exchangeable finite population.
The auxiliary state carries the parameter and independent design seed, which remain fixed
under the coordinate permutations. -/

namespace AcceleratedGN.Exchangeable

open Set MeasureTheory
open scoped Function

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Pasting measure-preserving changes of coordinates over their invariant selection events. -/
theorem select_preserves (μ : Measure Ω) (choose : Ω → ι) (T : ι → Ω → Ω)
    (hf : ∀ i, MeasurableSet {x | choose x=i}) (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hfix : ∀ i x, choose (T i x)=i ↔ choose x=i) :
    MeasurePreserving (fun x ↦ T (choose x) x) μ μ := by
  classical
  let F := fun i ↦ {x : Ω | choose x=i}
  have hsplit (s : Set Ω) : (fun x ↦ T (choose x) x) ⁻¹' s = ⋃ i, F i ∩ (T i) ⁻¹' s := by
    ext x
    constructor
    · intro h; exact mem_iUnion.mpr ⟨choose x,rfl,h⟩
    · intro h
      obtain ⟨i,hi,hx⟩ := mem_iUnion.mp h
      change choose x=i at hi
      simpa [hi] using hx
  have hm : Measurable (fun x ↦ T (choose x) x) := by
    intro s hs; rw [hsplit]
    exact MeasurableSet.iUnion (fun i ↦ (hf i).inter ((hT i).measurable hs))
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  have hparts (U : ι → Set Ω) : Pairwise (Disjoint on fun i ↦ F i ∩ U i) := by
    intro i j hne
    exact Set.disjoint_left.mpr (fun x hi hj ↦ hne (hi.1.symm.trans hj.1))
  rw [Measure.map_apply hm hs,hsplit,measure_iUnion (hparts _) (fun i ↦ (hf i).inter ((hT i).measurable hs))]
  have he (i : ι) : F i ∩ (T i) ⁻¹' s = (T i) ⁻¹' (F i ∩ s) := by
    ext x; exact and_congr_left' (hfix i x).symm
  have hval (i : ι) : μ (F i ∩ (T i) ⁻¹' s) = μ (F i ∩ s) := by
    rw [he i]; exact (hT i).measure_preimage ((hf i).inter hs).nullMeasurableSet
  simp_rw [hval]
  rw [← measure_iUnion (hparts (fun _ ↦ s)) (fun i ↦ (hf i).inter hs)]
  congr 1
  ext x
  exact ⟨fun h ↦ (mem_iUnion.mp h).elim fun _ h ↦ h.2, fun h ↦ mem_iUnion.mpr ⟨choose x,rfl,h⟩⟩

variable {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A] {n : ℕ}

def swapAt (k j : Fin n) (state : A × (Fin n → Y)) : A × (Fin n → Y) :=
  (state.1, fun i ↦ state.2 (Equiv.swap k j i))

/-- The next slot is chosen from the unseen suffix using only the seed and observed prefix. -/
theorem reveal (μ : Measure (A × (Fin n → Y))) (k : Fin n) (j : A × (Fin n → Y) → Fin n)
    (hmeas : Measurable j) (hfresh : ∀ s, k ≤ j s)
    (hpast : ∀ a x y, (∀ i < k, x i=y i) → j (a,x)=j (a,y))
    (hexch : ∀ i, MeasurePreserving (swapAt (Y := Y) (A := A) k i) μ μ) :
    MeasurePreserving (fun s ↦ swapAt k (j s) s) μ μ := by
  refine select_preserves μ j _ (fun i ↦ hmeas (measurableSet_singleton i)) hexch ?_
  intro i ⟨a,x⟩
  by_cases hi : k ≤ i
  · have h := hpast a (fun l ↦ x (Equiv.swap k i l)) x (fun l hl ↦ by
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hl) (ne_of_lt (hl.trans_le hi))])
    change j (a,fun l ↦ x (Equiv.swap k i l))=i ↔ j (a,x)=i
    rw [h]
  · have h1 := hfresh (swapAt k i (a,x))
    have h2 := hfresh (a,x)
    exact ⟨fun he ↦ (hi (he ▸ h1)).elim,fun he ↦ (hi (he ▸ h2)).elim⟩

/-- Any finite sequence of prefix-adaptive reveals preserves the whole joint law. -/
theorem reveals (μ : Measure Ω) (T : ℕ → Ω → Ω) (h : ∀ k, MeasurePreserving (T k) μ μ)
    (N : ℕ) : MeasurePreserving (Nat.rec id (fun k f ↦ T k ∘ f) N) μ μ := by
  induction N with
  | zero => exact MeasurePreserving.id μ
  | succ k ih => exact (h k).comp ih

end AcceleratedGN.Exchangeable
