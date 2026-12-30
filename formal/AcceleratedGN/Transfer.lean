import Mathlib

/-!
# The lazy guard of the accelerated Gauss--Newton method

At iteration `k` the method compares the value at the extrapolated point `y` with the value at
the previous iterate `x`. If `f y ≤ f x`, the step `z` computed from `y` is accepted. Otherwise a
second step `w` is computed from `x`, and the better of `z` and `w` is kept. The two results of
this file are the facts used in the paper:

* every nondecreasing one-step bound of the plain prox-linear step transfers to the accelerated
  iteration (`transfer_step`, `transfer_iterate`);
* the accepted value decreases by the sufficient decrease of the branch that was used
  (`guard_decrease`).
-/

namespace AcceleratedGN.Transfer

/-- The value kept by the lazy guard. -/
noncomputable def kept (fx fy fz fw : ℝ) : ℝ := if fy ≤ fx then fz else min fz fw

theorem kept_le_z (fx fy fz fw : ℝ) : kept fx fy fz fw ≤ fz := by
  unfold kept
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Monotone transfer: a nondecreasing one-step bound for steps from points of the level set
transfers from the plain method to the guarded accelerated method. -/
theorem transfer_step {Γ : ℝ → ℝ} (hΓ : Monotone Γ) {fx fy fz fw fstar : ℝ}
    (hz : fz - fstar ≤ Γ (fy - fstar)) (hw : fz - fstar ≤ Γ (fy - fstar) →
      fw - fstar ≤ Γ (fx - fstar)) :
    kept fx fy fz fw - fstar ≤ Γ (fx - fstar) := by
  unfold kept
  split_ifs with h
  · exact hz.trans (hΓ (by linarith))
  · have := hw hz
    have hm : min fz fw ≤ fw := min_le_right _ _
    linarith

/-- The same statement with an unconditional bound for the step from the previous iterate. -/
theorem transfer_step' {Γ : ℝ → ℝ} (hΓ : Monotone Γ) {fx fy fz fw fstar : ℝ}
    (hz : fz - fstar ≤ Γ (fy - fstar)) (hw : fw - fstar ≤ Γ (fx - fstar)) :
    kept fx fy fz fw - fstar ≤ Γ (fx - fstar) :=
  transfer_step hΓ hz (fun _ ↦ hw)

/-- Iterating a nondecreasing one-step bound. -/
theorem transfer_iterate {Γ : ℝ → ℝ} (hΓ : Monotone Γ) (δ : ℕ → ℝ)
    (h : ∀ k, δ (k+1) ≤ Γ (δ k)) (N : ℕ) : δ N ≤ Γ^[N] (δ 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (h n).trans (hΓ ih)

/-- Sufficient decrease of the guarded iteration: the kept value is below the previous value
minus the decrease certified by the branch that was used. -/
theorem guard_decrease {fx fy fz fw cz cw : ℝ} (hz : fz ≤ fy - cz) (hw : fw ≤ fx - cw) :
    kept fx fy fz fw ≤ fx - (if fy ≤ fx then cz else cw) := by
  unfold kept
  split_ifs with h
  · linarith
  · exact (min_le_right _ _).trans hw

/-- Summing the guarded decreases gives the stationarity estimate: the smallest certified
decrease over `N` iterations is at most the initial gap divided by `N`. -/
theorem min_decrease_le (f c : ℕ → ℝ) {flow : ℝ} (hlow : ∀ k, flow ≤ f k)
    (h : ∀ k, f (k+1) ≤ f k - c k) (N : ℕ) (hN : 0 < N) :
    ∃ k < N, c k ≤ (f 0 - flow)/N := by
  by_contra hcon
  push Not at hcon
  have hsum : ∀ n ≤ N, f n ≤ f 0 - ∑ k ∈ Finset.range n, c k := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [h m, ih (by omega)]
  have h1 := hsum N le_rfl
  have h2 : ∑ k ∈ Finset.range N, (f 0 - flow)/N < ∑ k ∈ Finset.range N, c k :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne')
      (fun k hk ↦ hcon k (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hNr.ne'] at h2
  linarith [hlow N]

end AcceleratedGN.Transfer
