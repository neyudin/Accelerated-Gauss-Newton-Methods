import AcceleratedGN.Attainment

/-! Measurable choice of an exact strongly convex subproblem solution. Measurability in
the data is pointwise; continuity is needed only in the decision variable for the smooth
part of the subproblem. The penalty can be discontinuous on the boundary of its domain. -/

namespace AcceleratedGN.MeasurableSteps

open Set Filter Topology MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A countable set in the graph of the penalty approximates every continuous perturbation. -/
theorem graph_candidates (C : Set E) (g : E → ℝ) (hC : C.Nonempty) :
    ∃ v : ℕ → E, (∀ i, v i ∈ C) ∧ ∀ h : E → ℝ, Continuous h → ∀ z ∈ C,
      ∀ e : ℝ, 0 < e → ∃ i, g (v i)+h (v i) < g z+h z+e := by
  let G := {p : E × ℝ | p.1 ∈ C ∧ p.2=g p.1}
  obtain ⟨w,hw⟩ := hC
  let : Nonempty G := ⟨⟨(w,g w),hw,rfl⟩⟩
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq G
  refine ⟨fun i ↦ (v i).val.1,fun i ↦ (v i).property.1,?_⟩
  intro h hh z hz e he
  let obs : G → ℝ := fun p ↦ p.val.2+h p.val.1
  have hc : Continuous obs := by dsimp [obs]; fun_prop
  obtain ⟨i,hi⟩ := hv.exists_mem_open (isOpen_lt hc continuous_const)
    (show {p : G | obs p < g z+h z+e}.Nonempty from ⟨⟨(z,g z),hz,rfl⟩,by change g z + h z < g z + h z + e; linarith⟩)
  change (v i).val.2+h (v i).val.1 < _ at hi
  exact ⟨i,by simpa only [(v i).property.2] using hi⟩

theorem argmin_measurable (C : Set E) (g : E → ℝ) (h : Ω → E → ℝ)
    (z : Ω → E) (H : Ω → ℝ) (hz : ∀ ω, z ω ∈ C) (hC : C.Nonempty)
    (hH : ∀ ω, 0 < H ω) (hc : ∀ ω, Continuous (h ω)) (hm : ∀ w, Measurable (fun ω ↦ h ω w))
    (hmin : ∀ ω, ∀ w ∈ C, g (z ω)+h ω (z ω)+H ω/2*‖w-z ω‖^2 ≤ g w+h ω w) :
    Measurable z := by
  classical
  obtain ⟨v,hv,hdense⟩ := graph_candidates C g hC
  let Q := fun ω i ↦ g (v i)+h ω (v i)
  have hQ (i : ℕ) : Measurable (fun ω ↦ Q ω i) := measurable_const.add (hm _)
  let e := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  let good := fun n ω i ↦ ∀ j, Q ω i ≤ Q ω j+e n
  have exists_good (n : ℕ) (ω : Ω) : ∃ i, good n ω i := by
    obtain ⟨i,hi⟩ := hdense _ (hc ω) _ (hz ω) _ (he n)
    refine ⟨i,fun j ↦ ?_⟩
    have hg := hmin ω (v j) (hv j)
    dsimp [Q]
    linarith [mul_nonneg (show 0 ≤ H ω/2 by linarith [hH ω]) (sq_nonneg ‖v j-z ω‖)]
  let idx := fun n ω ↦ Nat.find (exists_good n ω)
  have midx (n : ℕ) : Measurable (idx n) := by
    apply measurable_find
    intro i
    change MeasurableSet {ω | ∀ j, Q ω i ≤ Q ω j+e n}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j ↦ measurableSet_le (hQ i) ((hQ j).add measurable_const))
  have hi (n : ℕ) : Measurable (v ∘ idx n) := (measurable_of_countable v).comp (midx n)
  apply measurable_of_tendsto_metrizable hi
  apply tendsto_pi_nhds.mpr
  intro ω
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  have hb : 0 < H ω/2*δ^2 := by have := hH ω; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(H ω/2*δ^2))
  refine ⟨N,fun n hn ↦ ?_⟩
  have hn' : 2/(H ω/2*δ^2) < (n:ℝ)+1 := by
    exact hN.trans (by linarith [show (N:ℝ) ≤ n by exact_mod_cast hn])
  have he' : 2*e n < H ω/2*δ^2 := by
    dsimp [e]
    have ha := (div_lt_iff₀ hb).mp hn'
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨j,hj⟩ := hdense _ (hc ω) _ (hz ω) _ (he n)
  have hbest : Q ω (idx n ω) ≤ Q ω j+e n := Nat.find_spec (exists_good n ω) j
  have hg := hmin ω (v (idx n ω)) (hv _)
  change dist (v (idx n ω)) (z ω) < δ
  rw [dist_eq_norm]
  by_contra! hbig
  have hsq := (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr hbig
  dsimp [Q] at hbest
  nlinarith only [hg,hbest,hj,he',mul_le_mul_of_nonneg_left hsq (show 0 ≤ H ω/2 by linarith [hH ω])]

section Selection

variable {X : Type*} [MeasurableSpace X]

/-- Taking the first passing curvature and comparing its candidate with the incumbent
preserves measurability. The decision may use the data of the current trial. -/
theorem backtrack {p : ℕ → Ω → Prop} [∀ k, DecidablePred (p k)]
    (pass : ∀ ω, ∃ k, p k ω) (test : ∀ k, MeasurableSet {ω | p k ω})
    (trial : ℕ → Ω → X) (candidate : Ω → X) (mtrial : ∀ k, Measurable (trial k))
    (mc : Measurable candidate) (score : Ω → X → ℝ)
    (ms : Measurable (Function.uncurry score)) :
    let z := fun ω ↦ trial (Nat.find (pass ω)) ω
    Measurable (fun ω ↦ if score ω (z ω) ≤ score ω (candidate ω) then z ω else candidate ω) := by
  dsimp only
  have mz := Measurable.find mtrial test pass
  exact mz.ite (measurableSet_le (ms.comp (measurable_id.prodMk mz)) (ms.comp (measurable_id.prodMk mc))) mc

/-- Any finite sequence of jointly measurable updates has a measurable terminal iterate. -/
theorem iterates (x : ℕ → Ω → X) (update : ℕ → Ω × X → X)
    (start : Measurable (x 0)) (hm : ∀ i, Measurable (update i))
    (step : ∀ i ω, x (i+1) ω=update i (ω,x i ω)) (k : ℕ) : Measurable (x k) := by
  induction k with
  | zero => exact start
  | succ i ih =>
    have he : x (i+1) = update i ∘ (fun ω ↦ (ω,x i ω)) := funext (step i)
    rw [he]
    exact (hm i).comp (measurable_id.prodMk ih)

end Selection
end AcceleratedGN.MeasurableSteps
