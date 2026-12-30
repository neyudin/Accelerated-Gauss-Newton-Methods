import AcceleratedGN.Composite

/-! Existence and uniqueness of the regularized step for proper closed convex models.
The effective domain may be a nonclosed convex set. -/

namespace AcceleratedGN.Attainment

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem affine_minorant {C : Set E} {m : E → ℝ} {y : E} (hy : y ∈ C)
    (hc : ConvexOn ℝ C m) (hclosed : IsClosed {p : E × ℝ | p.1 ∈ C ∧ m p.1 ≤ p.2}) :
    ∃ (l : E →L[ℝ] ℝ) (a : ℝ), ∀ x ∈ C, l x+a ≤ m x := by
  let S := {p : E × ℝ | p.1 ∈ C ∧ m p.1 ≤ p.2}
  have hn : (y,m y-1) ∉ S := by simp [S]
  obtain ⟨L,b,hb,hS⟩ := geometric_hahn_banach_point_closed hc.convex_epigraph hclosed hn
  let u := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let v := L (0,1)
  have he (x : E) (t : ℝ) : L (x,t)=u x+t*v := by
    have hp : (x,t) = (x,0)+t • ((0,1):E×ℝ) := by simp
    rw [hp, map_add, map_smul]
    rfl
  have hb' : u y+(m y-1)*v < b := by simpa [he] using hb
  have hbound (x : E) (hx : x ∈ C) : b < u x+m x*v := by
    have h := hS (x,m x) (show (x,m x) ∈ S from ⟨hx,le_rfl⟩)
    simpa [he] using h
  have hv : 0 < v := by linarith [hbound y hy]
  refine ⟨(-v⁻¹) • u,b/v,fun x hx ↦ ?_⟩
  change -v⁻¹*u x + b/v ≤ m x
  apply (mul_le_mul_iff_of_pos_right hv).mp
  field_simp
  linarith [hbound x hx]

omit [InnerProductSpace ℝ E] in
/-- Continuous perturbations preserve the closed epigraph representation of a penalty. -/
theorem closed_add {C : Set E} {g h : E → ℝ}
    (hg : IsClosed {p : E × ℝ | p.1 ∈ C ∧ g p.1 ≤ p.2}) (hh : Continuous h) :
    IsClosed {p : E × ℝ | p.1 ∈ C ∧ g p.1+h p.1 ≤ p.2} := by
  have hp : Continuous (fun p : E × ℝ ↦ (p.1,p.2-h p.1)) := by fun_prop
  simpa only [preimage_ofPred_eq, le_sub_iff_add_le] using hg.preimage hp

theorem exists_unique_regularized [ProperSpace E] {C : Set E} {m : E → ℝ} {y : E}
    (hy : y ∈ C) (hc : ConvexOn ℝ C m)
    (hclosed : IsClosed {p : E × ℝ | p.1 ∈ C ∧ m p.1 ≤ p.2}) {H : ℝ} (hH : 0 < H) :
    ∃! z, AcceleratedGN.Solves C (fun x ↦ m x+H/2*‖x-y‖^2) H 0 z := by
  let Q := fun x ↦ m x+H/2*‖x-y‖^2
  let S := fun t : ℝ ↦ {x | x ∈ C ∧ Q x ≤ t}
  have hepi := closed_add hclosed (h := fun x ↦ H/2*‖x-y‖^2) (by fun_prop)
  have hS (t : ℝ) : IsClosed (S t) := hepi.preimage (f := fun x : E ↦ (x,t)) (by fun_prop)
  obtain ⟨l,a,ha⟩ := affine_minorant hy hc hclosed
  let B := |m y - l y - a| + ‖l‖
  let R := 1+2*B/H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ 2*B) hH.le]
  have hbound : S (Q y) ⊆ Metric.closedBall y R := by
    intro x hx
    obtain ⟨hx',hxq⟩ := hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra! h
    have hnorm : 1 < ‖x-y‖ := hR.trans_lt h
    have hl := l.le_opNorm (y-x)
    rw [map_sub, Real.norm_eq_abs, norm_sub_rev y x] at hl
    have hlin := (le_abs_self (l y - l x)).trans hl
    have hmy : Q y=m y := by simp [Q]
    rw [hmy] at hxq
    change m x+H/2*‖x-y‖^2 ≤ m y at hxq
    have haux : H/2*‖x-y‖^2 ≤ B*‖x-y‖ := by
      dsimp [B]
      nlinarith only [hxq, ha x hx', hlin, le_abs_self (m y-l y-a),
        mul_le_mul_of_nonneg_left hnorm.le (abs_nonneg (m y-l y-a))]
    have h' : 2*B/H < ‖x-y‖ := by dsimp [R] at h; linarith
    have h'' := (div_lt_iff₀ hH).1 h'
    nlinarith only [haux,mul_lt_mul_of_pos_right h'' (by linarith : 0 < ‖x-y‖)]
  have hcompact := (isCompact_closedBall y R).of_isClosed_subset (hS _) hbound
  have hlsc : LowerSemicontinuousOn Q (S (Q y)) := by
    refine lowerSemicontinuousOn_iff_preimage_Iic.mpr (fun t ↦ ⟨S t,hS t,?_⟩)
    ext x
    change (_ ∧ Q x ≤ t) ↔ (_ ∧ x ∈ C ∧ Q x ≤ t)
    aesop
  have hyS : y ∈ S (Q y) := ⟨hy,le_rfl⟩
  obtain ⟨z,hz,hm⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨y,hyS⟩ hcompact hlsc
  have hmin : IsMinOn Q C z := by
    intro w hw
    by_cases ht : Q w ≤ Q y
    · exact hm (show w ∈ S (Q y) from ⟨hw,ht⟩)
    · exact hz.2.trans (le_of_not_ge ht)
  have hsol := AcceleratedGN.exact_solves (AcceleratedGN.regularized_strong m y H hc) hz.1 hmin
  refine ⟨z,hsol,fun z' hz' ↦ ?_⟩
  have h1 := hsol.2 z' hz'.1
  have h2 := hz'.2 z hz.1
  change Q z ≤ Q z' - H/2*‖z'-z‖^2 + 0 at h1
  change Q z' ≤ Q z - H/2*‖z-z'‖^2 + 0 at h2
  rw [norm_sub_rev z z'] at h2
  by_contra hne
  nlinarith [mul_pos hH (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A measured residual and Jacobian need not agree with the derivative to define
a well-posed ordinary or auxiliary subproblem. -/
theorem composite_step [ProperSpace E] {C U : Set E} {F : E → V} {J : E → E →L[ℝ] V}
    {φ : V → ℝ} {g : E → ℝ} {L : ℝ} (h : AcceleratedGN.Composite.Assumptions C U F J φ g L)
    (r : V) (B : E →L[ℝ] V) {y : E} (hy : y ∈ C) {H a : ℝ} (hH : 0 < H) (ha : 0 < a) :
    ∃! z, AcceleratedGN.Solves C (fun x ↦ φ (r+B (x-y))+a*g x+H/2*‖x-y‖^2) H 0 z := by
  let loss := fun x : E ↦ φ (r+B (x-y))
  have hφ : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x z ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs] using h.loss_lipschitz x z
  have hcont : Continuous loss := hφ.continuous.comp (by fun_prop : Continuous (fun x : E ↦ r+B (x-y)))
  have hc : ConvexOn ℝ C loss := by
    refine ⟨h.penalty_convex.1,fun x _ z _ u v hu hv huv ↦ ?_⟩
    have hb : r+B ((u • x+v • z)-y) = u • (r+B (x-y))+v • (r+B (z-y)) := by
      rw [show u • x+v • z-y=u • (x-y)+v • (z-y) by rw [show v=1-u by linarith]; module]
      rw [map_add,map_smul,map_smul]
      rw [show v=1-u by linarith]
      module
    simpa only [loss,hb] using h.loss_convex.2 (mem_univ (r+B (x-y))) (mem_univ (r+B (z-y))) hu hv huv
  have hg : ConvexOn ℝ C (fun x ↦ a*g x) := h.penalty_convex.smul ha.le
  have hpre := h.penalty_closed.preimage
    (by fun_prop : Continuous (fun p : E×ℝ ↦ (p.1,p.2/a)))
  have hclosed : IsClosed {p : E×ℝ | p.1∈C ∧ a*g p.1 ≤ p.2} := by
    simpa only [preimage_ofPred_eq,le_div_iff₀ ha,mul_comm (g _) a] using hpre
  have together := closed_add (C := C) (g := fun x ↦ a*g x) (h := loss) hclosed hcont
  apply exists_unique_regularized hy (hc.add hg) _ hH
  simpa only [Pi.add_apply,loss,add_comm (a*g _) _] using together

end AcceleratedGN.Attainment
