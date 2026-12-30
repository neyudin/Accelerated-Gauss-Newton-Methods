import AcceleratedGN.RootBudget
import AcceleratedGN.Composite

/-! The two phase estimates from actual regularized steps with a sharp outer loss. -/

namespace AcceleratedGN.RootStep

open Set

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem estimates (A B : E →L[ℝ] V) (r b : V) (d : E) (φ : V → ℝ)
    {fz H γ k p q : ℝ} (hH : 0 < H) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 0 < k)
    (hA : ∀ v, k*‖v‖ ≤ ‖A.adjoint v‖) (hr : ‖b-r‖ ≤ p) (hB : ‖B-A‖ ≤ q)
    (hq : q ≤ γ*k/10) (h0 : φ 0=0) (hc : ConvexOn ℝ univ φ)
    (hsharp : ∀ v, γ*‖v‖ ≤ φ v) (hlip : ∀ u v, |φ u-φ v| ≤ ‖u-v‖)
    (hmin : ∀ w, φ (b+B d)+H/2*‖d‖^2 ≤ φ (b+B w)+H/2*‖w‖^2)
    (htaylor : fz ≤ φ (r+A d)+H/4*‖d‖^2) :
    (p ≤ (γ*k)^2/(100*H) →
      H*fz/(γ*k)^2 ≤ RootSampling.envelope (H*φ r/(γ*k)^2)) ∧
    (∀ τ, φ r ≤ τ → H*τ ≤ (γ*k)^2/6 → p ≤ τ/16 → fz ≤ τ/2) := by
  have hp0 := (norm_nonneg _).trans hr
  have hq0 := (norm_nonneg _).trans hB
  have hn (v : V) : 0 ≤ φ v := (mul_nonneg hγ.le (norm_nonneg _)).trans (hsharp v)
  let κ := γ*k
  have hκ : 0 < κ := mul_pos hγ hk
  have hqk : q < k := by nlinarith [mul_le_mul_of_nonneg_right hγ' hk.le]
  obtain ⟨w,hw,hlen⟩ := FixedOracle.perturbed_preimage A A r (q := 0) hk hA (by simp)
  rw [sub_zero] at hlen
  have hsize : ‖w‖ ≤ φ r/κ := by
    apply (le_div_iff₀ hκ).2
    dsimp [κ]
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).1 hlen) hγ.le,hsharp r]
  have herr (x : E) : |φ (b+B x)-φ (r+A x)| ≤ p+q*‖x‖ := by
    simpa using AcceleratedGN.affine_error φ r b A B x zero_le_one (by simpa using hlip) hr hB
  have reg (x : E) : fz ≤ φ (r+A x)+H/2*‖x‖^2+q*‖x‖+2*p+q^2/H := by
    have hy := FixedOracle.young q ‖d‖ (show 0 < H/2 by positivity)
    rw [show 2*(H/2)=H by ring] at hy
    linarith only [htaylor,(abs_le.mp (herr d)).1,(abs_le.mp (herr x)).2,hmin x,hy]
  constructor
  · intro hp
    have comp (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        fz ≤ (1-t+t*q/κ)*φ r+H/2*(t*φ r/κ)^2+2*p+q^2/H := by
      have hline : r+A (t • w)=(1-t) • r := by
        rw [map_smul,show A w= -r by calc A w = -r+(r+A w) := by abel
                                               _ = -r := by rw [hw,add_zero]]
        module
      have hconv := hc.2 (mem_univ r) (mem_univ (0:V)) (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
      simp only [smul_zero,add_zero,h0,smul_eq_mul,mul_zero] at hconv
      have h := reg (t • w)
      rw [hline,norm_smul,Real.norm_of_nonneg ht.1] at h
      have hlen' : t*‖w‖ ≤ t*φ r/κ := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hsize ht.1
      have hb := (sq_le_sq₀ (mul_nonneg ht.1 (norm_nonneg w)) ((mul_nonneg ht.1 (norm_nonneg w)).trans hlen')).2 hlen'
      have eq : (1-t+t*q/κ)*φ r=(1-t)*φ r+q*(t*φ r/κ) := by ring
      rw [eq]
      linarith only [h,hconv,mul_le_mul_of_nonneg_left hb hH.le,mul_le_mul_of_nonneg_left hlen' hq0]
    have hα : q/κ ≤ 1/10 := (div_le_iff₀ hκ).2 (by dsimp [κ]; linarith)
    have hβ : H*p/κ^2 ≤ 1/100 := by
      apply (div_le_iff₀ (sq_pos_of_pos hκ)).2
      linarith [(le_div_iff₀ (by positivity : 0 < 100*H)).1 hp]
    apply RootBudget.normalized_step (α := q/κ) (β := H*p/κ^2) (by positivity [hn r]) (by positivity) hα hβ
    intro t ht
    have h := mul_le_mul_of_nonneg_left (comp t ht) (show 0 ≤ H/κ^2 by positivity)
    convert h using 1 <;> dsimp [κ] <;> field_simp
  · intro τ hτ hsmall hp
    have hlocalModel := (FixedOracle.nondegenerate_step A B r b d φ (fz := fz) (L := H/2) hH (by linarith) hqk hA hB hr
      hn h0 hlip hmin (by linarith only [htaylor])).2
    have eq : (‖r‖+p)/(k-q) ≤ (φ r+γ*p)/(κ-γ*q) := by
      have hd : 0 < κ-γ*q := by dsimp [κ]; nlinarith [mul_pos hγ (sub_pos.mpr hqk)]
      apply (div_le_div_iff₀ (sub_pos.mpr hqk) hd).2
      dsimp [κ]
      nlinarith only [mul_le_mul_of_nonneg_right (hsharp r) (sub_pos.mpr hqk).le]
    have left0 : 0 ≤ (‖r‖+p)/(k-q) := by positivity [sub_pos.mpr hqk]
    have H' : fz ≤ p+q*((φ r+γ*p)/(κ-γ*q))+H/2*((φ r+γ*p)/(κ-γ*q))^2 := by
      have hs := (sq_le_sq₀ left0 (left0.trans eq)).2 eq
      linarith only [hlocalModel,mul_le_mul_of_nonneg_left eq hq0,mul_le_mul_of_nonneg_left hs hH.le]
    have hJ : 9*κ/10 ≤ κ-γ*q := by nlinarith [mul_le_mul_of_nonneg_right hγ' hq0]
    exact RootSampling.local_half ((hn r).trans hτ) hτ (hn r) hp0 hp hq0 hq hκ hJ hγ.le hγ' hH.le hsmall H'

end AcceleratedGN.RootStep
