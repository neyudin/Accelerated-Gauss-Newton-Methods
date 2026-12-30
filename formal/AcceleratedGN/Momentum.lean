import AcceleratedGN.Descent

/-! The estimate for scaled auxiliary models and its weighted telescoping sum. -/

namespace AcceleratedGN

/-- Combine the comparison at the ordinary trial, the scaled auxiliary comparison, and
the chord inequality at the point mixing the previous iterate and a solution. -/
theorem momentum_step {new old best modelZ modelW modelV modelStar gx gv gs φold φstar
    a H M zlen vlen Rold Rnew p pv q B ρ r ξz ξv : ℝ}
    (hHM : H ≤ M) (hH : 0 < H)
    (hval : new ≤ modelZ + H/4*zlen^2 + p + 2*pv + q*zlen)
    (hz : modelZ + H/2*zlen^2 ≤ modelW + H/2*a^2*vlen^2 + ξz)
    (hconv : modelW ≤ modelV + a*gv + (1-a)*gx)
    (hv : modelV + a*gv + M/2*a^2*vlen^2 ≤
      modelStar + a*gs + M/2*a^2*(Rold-Rnew) + ξv)
    (hpair : modelStar ≤ (1-a)*φold + a*φstar + ρ/2*a*(1-a)*B^2 +
      r/2*a^2*B^2 + p + q*a*B)
    (hold : old = φold + gx) (hbest : best = φstar + gs) :
    new - best + M/2*a^2*Rnew ≤ (1-a)*(old-best) + M/2*a^2*Rold +
      (ρ*a*(1-a)+r*a^2)*B^2/2 + 2*p + 2*pv + q*a*B + q^2/H + ξz + ξv := by
  have hs := slope_absorption q zlen hH
  have hm := mul_nonneg (sub_nonneg.mpr hHM) (mul_nonneg (sq_nonneg a) (sq_nonneg vlen))
  subst old best
  nlinarith only [hval, hz, hconv, hv, hpair, hs, hm]

/-- The inverse squared weights for a_k = 2/(k+1), using k = i+1. -/
noncomputable def weight (i : ℕ) : ℝ := ((i:ℝ)+2)^2/4

theorem weight_step (i : ℕ) :
    (1-2/((i:ℝ)+3))*weight (i+1) ≤ weight i := by
  dsimp [weight]
  push_cast
  field_simp
  nlinarith

/-- Increasing the momentum curvature preserves the estimate because objective gaps
are nonnegative. The local test curvature is free to decrease. -/
theorem normalize_step {G₁ G₀ R₁ R₀ e b c M P : ℝ} (hM : 0 < M)
    (hP : 0 < P) (hPM : P ≤ M) (hG : 0 ≤ G₀) (hc : 0 ≤ c)
    (hs : b*G₁ + M/2*R₁ ≤ c*G₀ + M/2*R₀ + b*e) :
    b*G₁/M + R₁/2 ≤ c*G₀/P + R₀/2 + b*e/M := by
  have hdiv := div_le_div_of_nonneg_right hs hM.le
  have hchange := div_le_div_of_nonneg_left (mul_nonneg hc hG) hP hPM
  rw [add_div, add_div, add_div] at hdiv
  have h₁ : M/2*R₁/M = R₁/2 := by field_simp
  have h₀ : M/2*R₀/M = R₀/2 := by field_simp
  rw [h₁,h₀] at hdiv
  linarith

theorem momentum_telescope (potential error : ℕ → ℝ)
    (h : ∀ k, potential (k+1) ≤ potential k + error k) (N : ℕ) :
    potential N ≤ potential 0 + ∑ k ∈ Finset.range N, error k := by
  simpa using telescope potential (fun _ ↦ 0) error (by simpa using h) N

end AcceleratedGN
