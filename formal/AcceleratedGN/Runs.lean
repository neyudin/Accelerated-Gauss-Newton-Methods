import AcceleratedGN.FixedRates
import AcceleratedGN.Regimes
import AcceleratedGN.Transfer

/-! The two safeguards and their trajectories. The one-step oracle is needed only on
the initial level set, even when the rejected extrapolated point is outside that set. -/

namespace AcceleratedGN.Runs

open Set

inductive Method | guarded | restart

noncomputable def base {X : Type*} (f : X → ℝ) (x y : X) : X := if f y ≤ f x then y else x

noncomputable def next {X : Type*} (method : Method) (f : X → ℝ) (x y z w : X) : X :=
  if f y ≤ f x then z else
    match method with
    | .restart => w
    | .guarded => if f z ≤ f w then z else w

theorem certified {X : Type*} (method : Method) (f : X → ℝ) (x y z w : X) :
    f (base f x y) ≤ f x ∧ f (next method f x y z w) ≤ f (if f y ≤ f x then z else w) := by
  by_cases h : f y ≤ f x
  · simp [base,next,h]
  · cases method <;> simp [base,next,h]
    split <;> simp_all

/-- The base and the kept value are inside the initial level set for both algorithms.
The two trial steps may use different curvatures. -/
theorem trajectory {X : Type*} (method : Method) (f : X → ℝ) (x y z w : ℕ → X) (fstar : ℝ)
    (Γ : ℝ → ℝ) (hΓ : Monotone Γ)
    (hx : ∀ k, x (k+1)=next method f (x k) (y k) (z k) (w k))
    (hz : ∀ k, f (y k) ≤ f (x 0) →
      f (z k) ≤ f (y k) ∧ f (z k)-fstar ≤ Γ (f (y k)-fstar))
    (hw : ∀ k, f (x k) ≤ f (x 0) →
      f (w k) ≤ f (x k) ∧ f (w k)-fstar ≤ Γ (f (x k)-fstar)) :
    ∀ n, f (x n) ≤ f (x 0) ∧ f (base f (x n) (y n)) ≤ f (x 0) ∧
      f (x n)-fstar ≤ Γ^[n] (f (x 0)-fstar) := by
  have one (k : ℕ) (h : f (x k) ≤ f (x 0)) :
      f (x (k+1)) ≤ f (x k) ∧ f (x (k+1))-fstar ≤ Γ (f (x k)-fstar) := by
    have cert := (certified method f (x k) (y k) (z k) (w k)).2
    rw [← hx] at cert
    by_cases hb : f (y k) ≤ f (x k)
    · rw [ite_eq_left hb] at cert
      obtain ⟨hd,hg⟩ := hz k (hb.trans h)
      refine ⟨cert.trans (hd.trans hb),?_⟩
      linarith [hg.trans (hΓ (by linarith : f (y k)-fstar ≤ f (x k)-fstar))]
    · rw [ite_eq_right hb] at cert
      obtain ⟨hd,hg⟩ := hw k h
      exact ⟨cert.trans hd,by linarith⟩
  have lev (n : ℕ) : f (x n) ≤ f (x 0) := by
    induction n with
    | zero => rfl
    | succ k ih => exact (one k ih).1.trans ih
  intro n
  exact ⟨lev n,((certified method f (x n) (y n) (z n) (w n)).1).trans (lev n),
    Transfer.transfer_iterate hΓ (fun k ↦ f (x k)-fstar) (fun k ↦ (one k (lev k)).2) n⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One accepted prox-linear step with an arbitrary comparator on the model sublevel
set from the linearized error bound. -/
theorem leb_trial {C : Set E} (f m : E → ℝ) {u z w : E} {H Hmax κ best : ℝ}
    (hm : ConvexOn ℝ C m) (hu : u∈C) (hw : w∈C) (he : m u=f u)
    (hH : 0 < H) (hmax : H ≤ Hmax) (hk : 0 < κ)
    (hs : AcceleratedGN.Solves C (fun x ↦ m x+H/2*‖x-u‖^2) H 0 z)
    (htest : f z ≤ m z+H/2*‖z-u‖^2)
    (hvalue : m w ≤ best) (hdist : ‖w-u‖ ≤ (f u-best)/κ) (hbest : best ≤ f u) :
    f z-best ≤ Regimes.gamma Hmax κ (f u-best) := by
  apply Regimes.leb_step (hH.trans_le hmax) hk (sub_nonneg.mpr hbest)
  intro t ht ht1
  let v := AcceleratedGN.blend t u w
  have hmem : v∈C := hm.1 hu hw (sub_nonneg.mpr ht1) ht (by ring)
  have hc := hm.2 hu hw (sub_nonneg.mpr ht1) ht (show 1-t+t=1 by ring)
  change m v ≤ (1-t)*m u+t*m w at hc
  rw [he] at hc
  have hv : v-u=t • (w-u) := by dsimp [v,AcceleratedGN.blend]; module
  have hq := hs.2 v hmem
  change m z+H/2*‖z-u‖^2 ≤ m v+H/2*‖v-u‖^2-H/2*‖v-z‖^2+0 at hq
  rw [hv,norm_smul,Real.norm_of_nonneg ht] at hq
  have hd := mul_le_mul_of_nonneg_left hdist ht
  have hb := (sq_le_sq₀ (mul_nonneg ht (norm_nonneg _)) ((mul_nonneg ht (norm_nonneg _)).trans hd)).2 hd
  have hh := mul_le_mul hmax hb (sq_nonneg _) (hH.trans_le hmax).le
  have hv' := mul_le_mul_of_nonneg_left hvalue ht
  have e : Hmax*(t*((f u-best)/κ))^2/2=Hmax*t^2*(f u-best)^2/(2*κ^2) := by ring
  linarith only [htest,hq,hc,hv',hh,e,mul_nonneg hH.le (sq_nonneg ‖v-z‖)]

end AcceleratedGN.Runs
