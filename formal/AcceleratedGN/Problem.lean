import AcceleratedGN.Attainment
import AcceleratedGN.Runs
import AcceleratedGN.Models

/-! Definitions of the affine model, its unique step and the two problem classes.
The objective and the penalty are evaluated only on the effective domain. -/
namespace AcceleratedGN.Problem

open Set

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Linearization (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  residual : V
  jacobian : E →L[ℝ] V

noncomputable def model (u : E) (data : Linearization E V) (φ : V → ℝ) (g : E → ℝ) (z : E) : ℝ :=
  φ (data.residual+data.jacobian (z-u))+g z

def Within (data exact : Linearization E V) (p q : ℝ) : Prop :=
  ‖data.residual-exact.residual‖ ≤ p ∧ ‖data.jacobian-exact.jacobian‖ ≤ q

theorem measured_error (u z : E) (data exact : Linearization E V) (φ : V → ℝ) (g : E → ℝ)
    {p q : ℝ} (h : Within data exact p q) (hl : ∀ a b, |φ a-φ b| ≤ ‖a-b‖) :
    |model u data φ g z-model u exact φ g z| ≤ p+q*‖z-u‖ := by
  have H := AcceleratedGN.affine_error φ exact.residual data.residual exact.jacobian data.jacobian
    (z-u) (hK := zero_le_one) (fun a b ↦ by simpa using hl a b) h.1 h.2
  simpa [model] using H

def Minorizes (C : Set E) (f : E → ℝ) (m : E → E → ℝ) : Prop :=
  ∀ u∈C, ∀ w∈C, m u w ≤ f w

def LinearizedErrorBound (C : Set E) (f : E → ℝ) (m : E → E → ℝ) (level best κ : ℝ) : Prop :=
  0 < κ ∧ ∀ u∈C, f u ≤ level → ∃ w∈C, m u w ≤ best ∧ ‖w-u‖ ≤ (f u-best)/κ

def SharpLoss (φ : V → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ φ 0=0 ∧ ∀ v, γ*‖v‖ ≤ φ v

def ModelPL (C : Set E) (f decrease : E → ℝ) (level best rate : ℝ) : Prop :=
  0 < rate ∧ rate ≤ 1 ∧ ∀ u∈C, f u ≤ level → rate*(f u-best) ≤ decrease u

/-- Both curvature constants are minima over closed affine inequalities in one real
parameter. The index may be a feasible pair, or two feasible endpoints and a weight. -/
theorem least_curvature {I : Type*} (lhs slope : I → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (atL : ∀ i, lhs i ≤ L*slope i) :
    ∃ r, IsLeast {a : ℝ | 0 ≤ a ∧ ∀ i, lhs i ≤ a*slope i} r ∧ r ≤ L := by
  let S := {a : ℝ | 0 ≤ a ∧ ∀ i, lhs i ≤ a*slope i}
  have closed : IsClosed S := by
    have he : S = Ici 0 ∩ ⋂ i, {a : ℝ | lhs i ≤ a*slope i} := by ext a; simp [S]
    rw [he]
    exact isClosed_Ici.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_id.mul continuous_const))
  have h : L ∈ S := ⟨hL,atL⟩
  have lower : BddBelow S := ⟨0,fun _ ht ↦ ht.1⟩
  have least := closed.isLeast_csInf ⟨L,h⟩ lower
  exact ⟨_,least,least.2 h⟩

omit [InnerProductSpace ℝ E] in
theorem sharp_minorizing {C : Set E} {f : E → ℝ} {m : E → E → ℝ} {level best κ : ℝ}
    (hκ : 0 < κ) (minor : Minorizes C f m)
    (near : ∀ u∈C, f u ≤ level → ∃ w∈C, f w=best ∧ κ*‖w-u‖ ≤ f u-best) :
    LinearizedErrorBound C f m level best κ := by
  refine ⟨hκ,?_⟩
  intro u hu hlev
  obtain ⟨w,hw,he,hd⟩ := near u hu hlev
  refine ⟨w,hw,he ▸ minor u hu w hw, (le_div_iff₀ hκ).2 (by linarith)⟩

variable [ProperSpace E] {C U : Set E} {F : E → V} {J : E → E →L[ℝ] V}
    {φ : V → ℝ} {g : E → ℝ} {L : ℝ}

noncomputable def step (h : Composite.Assumptions C U F J φ g L)
    (u : E) (hu : u∈C) (H : ℝ) (hH : 0 < H) (data : Linearization E V) : E :=
  Classical.choose (Attainment.composite_step h data.residual data.jacobian hu hH zero_lt_one).exists

theorem step_solves (h : Composite.Assumptions C U F J φ g L)
    (u : E) (hu : u∈C) (H : ℝ) (hH : 0 < H) (data : Linearization E V) :
    AcceleratedGN.Solves C (fun w ↦ model u data φ g w+H/2*‖w-u‖^2) H 0 (step h u hu H hH data) := by
  simpa [model,step] using Classical.choose_spec
    (Attainment.composite_step h data.residual data.jacobian hu hH zero_lt_one).exists

noncomputable def mapping (h : Composite.Assumptions C U F J φ g L)
    (u : E) (hu : u∈C) (H : ℝ) (hH : 0 < H) : E :=
  H • (u-step h u hu H hH ⟨F u,J u⟩)

theorem stationary (h : Composite.Assumptions C U F J φ g L)
    (u : E) (hu : u∈C) (H : ℝ) (hH : 0 < H) :
    IsMinOn (model u ⟨F u,J u⟩ φ g) C u ↔ mapping h u hu H hH = 0 :=
  Composite.stationary_iff_fixed hH hu (step_solves h u hu H hH ⟨F u,J u⟩)

end AcceleratedGN.Problem
