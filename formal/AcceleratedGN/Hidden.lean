import AcceleratedGN.Regimes
import AcceleratedGN.Transfer

/-! Convexity after a change of variables supplies feasible comparisons for the ordinary
Gauss–Newton model. The bounds below use only the accepted comparator and the guard. -/

namespace AcceleratedGN.Hidden

open Set

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Representation (X : Set E) (f : E → ℝ) (c : E → V) (h : V → ℝ) (μ : ℝ) : Prop where
  positive : 0 < μ
  convex_loss : ConvexOn ℝ (c '' X) h
  growth : ∀ x ∈ X, ∀ y ∈ X, μ*‖x-y‖ ≤ ‖c x-c y‖
  factorization : ∀ x ∈ X, f x=h (c x)

omit [NormedSpace ℝ E] in
theorem curve {X : Set E} {f : E → ℝ} {c : E → V} {h : V → ℝ} {μ t : ℝ}
    (rep : Representation X f c h μ) {u opt : E} (hu : u ∈ X) (ho : opt ∈ X)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ w ∈ X, f w ≤ (1-t)*f u + t*f opt ∧ ‖w-u‖ ≤ t*‖c u-c opt‖/μ := by
  have ha := sub_nonneg.mpr ht1
  have hs : 1-t+t=1 := by ring
  have hc := rep.convex_loss.1 (mem_image_of_mem c hu) (mem_image_of_mem c ho) ha ht hs
  obtain ⟨w, hw, he⟩ := hc
  refine ⟨w,hw,?_,?_⟩
  · rw [rep.factorization _ hw, rep.factorization _ hu, rep.factorization _ ho, he]
    exact rep.convex_loss.2 (mem_image_of_mem c hu) (mem_image_of_mem c ho) ha ht hs
  · have g := rep.growth w hw u hu
    have e : c w-c u=t • (c opt-c u) := by rw [he]; module
    rw [e,norm_smul,Real.norm_of_nonneg ht,norm_sub_rev (c opt) (c u)] at g
    exact (le_div_iff₀ rep.positive).2 (by linarith)

omit [NormedSpace ℝ E] in
theorem one_step {X : Set E} {f m : E → ℝ} {c : E → V} {h : V → ℝ} {μ t H L : ℝ}
    (rep : Representation X f c h μ) {u opt z : E} (hu : u ∈ X) (ho : opt ∈ X)
    (hcoef : 0 ≤ H+L) (hstep : ∀ w ∈ X, f z ≤ m w + H/2*‖w-u‖^2)
    (hmodel : ∀ w ∈ X, m w ≤ f w + L/2*‖w-u‖^2) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    f z-f opt ≤ (1-t)*(f u-f opt) + (H+L)*t^2/(2*μ^2)*‖c u-c opt‖^2 := by
  obtain ⟨w,hw,hv,hd⟩ := curve rep hu ho ht ht1
  have hs := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hd)).2 hd) hcoef
  calc
    _ ≤ (1-t)*(f u-f opt) + (H+L)/2*(t*‖c u-c opt‖/μ)^2 := by
      nlinarith only [hs, hstep w hw, hmodel w hw, hv]
    _ = _ := by ring

/-- Uniform bounded transformed level set, with the endpoint obtained by a full first step. -/
theorem bounded_rate (gap : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, gap (n+1) ≤ (1-t)*gap n + A/2*t^2)
    (n : ℕ) : gap (n+1) ≤ 2*A/((n:ℝ)+4) := by
  induction n with
  | zero =>
    have h := hstep 0 1 ⟨by norm_num,le_rfl⟩
    norm_num at h ⊢
    linarith
  | succ n ih =>
    let b : ℝ := n+4
    have hb : 4 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hb0 : 0 < b := by linarith
    have hb1 : 0 < b+1 := by linarith
    let t : ℝ := 2/(b+1)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨by dsimp [t]; positivity, (div_le_iff₀ hb1).2 (by linarith)⟩
    have h := hstep (n+1) t ht
    change gap (n+1) ≤ 2*A/b at ih
    have ih' := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht.2)
    rw [Nat.cast_succ, show (n:ℝ)+1+4=b+1 by dsimp [b]; ring]
    apply h.trans (add_le_add ih' (le_refl _) |>.trans ?_)
    dsimp [t]
    field_simp
    nlinarith

/-- Hidden quadratic growth gives a fixed contraction for every accepted iteration. -/
theorem quadratic_growth_rate (gap : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hg : ∀ n, 0 ≤ gap n)
    (hstep : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, gap (n+1) ≤ (1-t+b*t^2)*gap n)
    (n : ℕ) : gap n ≤ (1-min (1/2) (1/(4*b)))^n*gap 0 := by
  let q := 1-min (1/2:ℝ) (1/(4*b))
  have hq : 0 ≤ q := by dsimp [q]; linarith [min_le_left (1/2:ℝ) (1/(4*b))]
  have step (i : ℕ) : gap (i+1) ≤ q*gap i := by
    by_cases hlarge : 1/2 ≤ b
    · have hb2 : 0 < 2*b := by positivity
      have ht : 1/(2*b) ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity, (div_le_iff₀ hb2).mpr (by linarith)⟩
      have hq' : 1/(4*b) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have e : 1-1/(2*b)+b*(1/(2*b))^2=q := by
        dsimp [q]; rw [min_eq_right hq']; field_simp; ring
      rw [← e]; exact hstep i _ ht
    · have hq' : 1/2 ≤ 1/(4*b) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h := hstep i 1 ⟨by norm_num,le_rfl⟩
      dsimp [q]; rw [min_eq_left hq']
      simp at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (hg i))
  change gap n ≤ q^n*gap 0
  induction n with
  | zero => simp
  | succ n ih =>
    simpa [pow_succ, mul_left_comm, mul_comm, mul_assoc] using
      (step n).trans (mul_le_mul_of_nonneg_left ih hq)

theorem sharp_growth_step {s next k H : ℝ} (hH : 0 < H) (hk : 0 < k) (hs : 0 ≤ s)
    (hc : ∀ t, 0 ≤ t → t ≤ 1 → next ≤ (1-t)*s+H*t^2*s^2/(2*k^2)) :
    next ≤ AcceleratedGN.Regimes.gamma H k s :=
  AcceleratedGN.Regimes.leb_step hH hk hs hc

end AcceleratedGN.Hidden
