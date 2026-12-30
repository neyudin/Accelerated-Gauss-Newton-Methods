import AcceleratedGN.Protocols
import Mathlib

/-! Reducing arbitrary adaptive affine-root queries to an ordered population sample. -/

namespace AcceleratedGN.Statistical

open MeasureTheory
open scoped ENNReal

inductive Query : ℕ → Type
  | report (estimate : ℝ) : Query 0
  | observe {n : ℕ} (base : ℝ) (next : ℝ → Query n) : Query (n+1)

/-- At a requested base x, the next response is s*x minus one observed component.
The sample vector may have any joint law, including uniform sampling without replacement. -/
noncomputable def evaluate (s : ℝ) {n : ℕ} (rule : Query n) : (Fin n → ℝ) → ℝ :=
  match rule with
  | .report x => fun _ ↦ x
  | .observe x next => fun v ↦ evaluate s (next (s*x-v 0)) (Fin.tail v)

/-- Conversely, sample any desired statistic at the fixed base zero. -/
noncomputable def fromStatistic : (n : ℕ) → ((Fin n → ℝ) → ℝ) → Query n
  | 0, h => .report (h Fin.elim0)
  | n+1, h => .observe 0 (fun y ↦ fromStatistic n fun tail ↦ h (Fin.cons (-y) tail))

theorem evaluate_statistic (s : ℝ) (n : ℕ) (h : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) :
    evaluate s (fromStatistic n h) v = h v := by
  induction n with
  | zero =>
    change h Fin.elim0 = h v
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [fromStatistic,evaluate,mul_zero,zero_sub,neg_neg]
    rw [ih]
    congr 1
    exact Fin.cons_self_tail v

/-- Equality of the attainable uniform risks for any family of sampling laws.  Risk
is normalized in squared intercept units, i.e., s squared times squared root loss. -/
theorem uniform_risk_equivalent {Θ : Type*} {n : ℕ} (s : ℝ) (hs : s ≠ 0)
    (θ : Θ → ℝ) (law : Θ → Measure (Fin n → ℝ)) (bound : ℝ≥0∞) :
    (∃ rule : Query n, Measurable (evaluate s rule) ∧ ∀ i, (∫⁻ v, ENNReal.ofReal ((s*evaluate s rule v-θ i)^2) ∂law i) ≤ bound) ↔
    (∃ h : (Fin n → ℝ) → ℝ, Measurable h ∧ ∀ i, (∫⁻ v, ENNReal.ofReal ((h v-θ i)^2) ∂law i) ≤ bound) := by
  constructor
  · rintro ⟨rule,hm,h⟩
    exact ⟨fun v ↦ s*evaluate s rule v,measurable_const.mul hm,h⟩
  · rintro ⟨h,hmeas,hrisk⟩
    use fromStatistic n (fun v ↦ h v/s)
    constructor
    · simpa only [show evaluate s (fromStatistic n (fun v ↦ h v/s)) = (fun v ↦ h v/s) from
          funext (evaluate_statistic s n _)] using hmeas.div_const s
    · intro i
      have he (v : Fin n → ℝ) : s*(h v/s)=h v := by field_simp
      simpa only [evaluate_statistic,he] using hrisk i

/-- The reflection step in the finite-population lower bound. The complete measure
is preserved by reflection, even conditional on the observed centered coordinates. -/
theorem reflection_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω ≃ᵐ Ω) (hp : MeasurePreserving T μ μ) (estimate u : Ω → ℝ)
    (he : ∀ ω, estimate (T ω)=estimate ω) (hu : ∀ ω, u (T ω) = -u ω)
    (he₂ : Integrable (fun ω ↦ (estimate ω)^2) μ) (hu₂ : Integrable (fun ω ↦ (u ω)^2) μ)
    (hr : Integrable (fun ω ↦ (estimate ω-u ω)^2) μ)
    (hr' : Integrable (fun ω ↦ (estimate ω+u ω)^2) μ) :
    ∫ ω, (u ω)^2 ∂μ ≤ ∫ ω, (estimate ω-u ω)^2 ∂μ := by
  have hflip := hp.integral_comp' (fun ω ↦ (estimate ω-u ω)^2)
  change (∫ ω, (estimate (T ω)-u (T ω))^2 ∂μ) = _ at hflip
  simp only [he, hu, sub_neg_eq_add] at hflip
  have hsum : (∫ ω, (estimate ω-u ω)^2+(estimate ω+u ω)^2 ∂μ) =
      ∫ ω, 2*((estimate ω)^2+(u ω)^2) ∂μ := by
    congr 1
    funext ω
    ring
  rw [integral_add hr hr',hflip,integral_const_mul,integral_add he₂ hu₂] at hsum
  have hnonneg : 0 ≤ ∫ ω, (estimate ω)^2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  linarith

end AcceleratedGN.Statistical
