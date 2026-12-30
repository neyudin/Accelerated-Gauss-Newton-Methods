import Mathlib

/-! Exact information radius for a scalar affine residual under mixed observation error. -/

namespace AcceleratedGN.Interval

noncomputable section

def possible (a η x y z : ℝ) : Prop := |y-(x-z)| ≤ a+η*|x-z|

def plateau (a η : ℝ) : ℝ := 2*a/(1-η)
def edge (a η w : ℝ) : ℝ := (2*a+η*w)/(1+η)
def width (a η w : ℝ) : ℝ := min w (max (plateau a η) (edge a η w))

theorem common_necessary {a η x y l u : ℝ}
    (hl : possible a η x y l) (hu : possible a η x y u) :
    u-l ≤ 2*a+η*(|x-l|+|x-u|) := by
  obtain ⟨hl', _⟩ := abs_le.mp hl
  obtain ⟨_, hu'⟩ := abs_le.mp hu
  linarith

/-- A single explicit reply is valid on the entire surviving interval. -/
theorem common_sufficient {a η x l u : ℝ} (hη : 0 ≤ η) (hlt : η ≤ 1)
    (hc : u-l ≤ 2*a+η*(|x-l|+|x-u|)) :
    ∃ y, ∀ z ∈ Set.Icc l u, possible a η x y z := by
  refine ⟨x-u+a+η*|x-u|, ?_⟩
  intro z hz
  obtain ⟨hl,hu⟩ := hz
  have hd₁ : |x-l| ≤ |x-z| + (z-l) := by
    calc
      _ = |(x-z)+(z-l)| := by ring_nf
      _ ≤ _ := by simpa [abs_of_nonneg (sub_nonneg.mpr hl)] using abs_add_le (x-z) (z-l)
  have hd₂ : |x-u| ≤ |x-z| + (u-z) := by
    calc
      _ = |(x-z)+(z-u)| := by ring_nf
      _ ≤ _ := by simpa [abs_of_nonpos (sub_nonpos.mpr hu)] using abs_add_le (x-z) (z-u)
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hd₁ hη, mul_nonneg (sub_nonneg.mpr hlt)
      (sub_nonneg.mpr hl)]
  · nlinarith [mul_le_mul_of_nonneg_left hd₂ hη, mul_nonneg (sub_nonneg.mpr hlt)
      (sub_nonneg.mpr hu)]

theorem midpoint_upper {a η L U y l u : ℝ} (hη : 0 ≤ η) (hlt : η < 1)
    (hlu : l ≤ u) (hl : l ∈ Set.Icc L U) (hu : u ∈ Set.Icc L U)
    (hl' : possible a η ((L+U)/2) y l) (hu' : possible a η ((L+U)/2) y u) :
    u-l ≤ width a η (U-L) := by
  let x := (L+U)/2
  have hc := common_necessary hl' hu'
  change u-l ≤ 2*a+η*(|x-l|+|x-u|) at hc
  obtain ⟨hLl, hlU⟩ := hl
  obtain ⟨hLu, huU⟩ := hu
  apply le_min (by linarith)
  by_cases hx₁ : x ≤ l
  · by_cases hx₂ : x ≤ u
    · apply le_trans _ (le_max_right ..)
      apply (le_div_iff₀ (show 0 < 1+η by linarith)).mpr
      rw [abs_of_nonpos (sub_nonpos.mpr hx₁), abs_of_nonpos (sub_nonpos.mpr hx₂)] at hc
      dsimp [x] at hc
      nlinarith [mul_nonneg hη (sub_nonneg.mpr huU)]
    · exfalso
      linarith
  · have hx : l ≤ x := le_of_not_ge hx₁
    rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hc
    by_cases hx₂ : x ≤ u
    · apply le_trans _ (le_max_left ..)
      apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
      rw [abs_of_nonpos (sub_nonpos.mpr hx₂)] at hc
      linarith
    · apply le_trans _ (le_max_right ..)
      apply (le_div_iff₀ (show 0 < 1+η by linarith)).mpr
      rw [abs_of_nonneg (by linarith : 0 ≤ x-u)] at hc
      dsimp [x] at hc
      nlinarith [mul_nonneg hη (sub_nonneg.mpr hLl)]

theorem width_mono {a η : ℝ} (hη : 0 ≤ η) : Monotone (width a η) := by
  intro w W h
  apply min_le_min h
  apply max_le_max (le_refl _)
  apply div_le_div_of_nonneg_right _ (by linarith)
  gcongr

theorem adversary_interval {a η L U : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hlt : η < 1)
    (hLU : L ≤ U) (x : ℝ) :
    ∃ l u y, L ≤ l ∧ u ≤ U ∧ l ≤ u ∧ u-l = width a η (U-L) ∧
      ∀ z ∈ Set.Icc l u, possible a η x y z := by
  let W := U-L
  let P := plateau a η
  let C := edge a η W
  have hW : 0 ≤ W := sub_nonneg.mpr hLU
  have hd : 0 < 1+η := by linarith
  have hp : 0 ≤ P := div_nonneg (by positivity) (sub_pos.mpr hlt).le
  have hc : 0 ≤ C := div_nonneg (by positivity) hd.le
  have he : C*(1+η) = 2*a+η*W := by dsimp [C,edge]; field_simp
  by_cases hcp : C ≤ P
  · let d := min W P
    have hd₀ : 0 ≤ d := le_min hW hp
    have hdw : d ≤ W := min_le_left .. 
    have hdp : d ≤ P := min_le_right ..
    have hb := (le_div_iff₀ (sub_pos.mpr hlt)).mp hdp
    have hdist : d ≤ |x-L|+|x-(L+d)| := by
      linarith [le_abs_self (x-L), neg_abs_le (x-(L+d))]
    have hcompat : L+d-L ≤ 2*a+η*(|x-L|+|x-(L+d)|) := by
      nlinarith [mul_le_mul_of_nonneg_left hdist hη]
    obtain ⟨y,hy⟩ := common_sufficient hη hlt.le hcompat
    refine ⟨L,L+d,y,le_rfl,?_,by linarith,?_,hy⟩
    · change d ≤ U-L at hdw
      linarith
    · change L+d-L = min W (max P C)
      rw [max_eq_left hcp]
      ring
  · have hpc : P < C := lt_of_not_ge hcp
    have hstrong := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hpc
    have half : 2*C < W := by
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left hn hη]
    have ww : width a η W = C := by
      change min W (max P C) = C
      rw [max_eq_right hpc.le, min_eq_right (by linarith)]
    dsimp [W] at half
    by_cases hx : x ≤ (L+U)/2
    · have hcompat : U-(U-C) ≤ 2*a+η*(|x-(U-C)|+|x-U|) := by
        rw [abs_of_nonpos (by linarith : x-(U-C) ≤ 0), abs_of_nonpos (by linarith : x-U ≤ 0)]
        dsimp [W] at he
        nlinarith [mul_nonneg hη (show 0 ≤ L+U-2*x by linarith)]
      obtain ⟨y,hy⟩ := common_sufficient hη hlt.le hcompat
      exact ⟨U-C,U,y,by linarith,le_rfl,by linarith,by rw [show U-L=W by rfl,ww]; ring,hy⟩
    · have hcompat : L+C-L ≤ 2*a+η*(|x-L|+|x-(L+C)|) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x-L), abs_of_nonneg (by linarith : 0 ≤ x-(L+C))]
        dsimp [W] at he
        nlinarith [mul_nonneg hη (show 0 ≤ 2*x-L-U by linarith)]
      obtain ⟨y,hy⟩ := common_sufficient hη hlt.le hcompat
      exact ⟨L,L+C,y,le_rfl,by linarith,by linarith,by rw [show U-L=W by rfl,ww]; ring,hy⟩

/-- Each continuation can depend on the complete preceding observation history. -/
inductive Strategy : ℕ → Type
  | report (out : ℝ) : Strategy 0
  | query {k} (x : ℝ) (next : ℝ → Strategy k) : Strategy (k+1)

def bad (a η z threshold : ℝ) : {k : ℕ} → Strategy k → Prop
  | _, .report out => threshold ≤ |out-z|
  | _, .query x next => ∃ y, possible a η x y z ∧ bad a η z threshold (next y)

def upperRisk (a η z bound : ℝ) : {k : ℕ} → Strategy k → Prop
  | _, .report out => |out-z| ≤ bound
  | _, .query x next => ∀ y, possible a η x y z → upperRisk a η z bound (next y)

theorem minimax_lower {a η L U : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hlt : η < 1)
    (hLU : L ≤ U) {n : ℕ} (tree : Strategy n) :
    ∃ z ∈ Set.Icc L U, bad a η z (((width a η)^[n] (U-L))/2) tree := by
  induction tree generalizing L U with
  | report out =>
    simp only [Function.iterate_zero, id_eq, bad]
    by_cases hx : out ≤ (L+U)/2
    · exact ⟨U, ⟨hLU,le_rfl⟩, by linarith [neg_abs_le (out-U)]⟩
    · exact ⟨L, ⟨le_rfl,hLU⟩, by linarith [le_abs_self (out-L)]⟩
  | query x next ih =>
    obtain ⟨l,u,y,hLl,huU,hlu,hw,hy⟩ := adversary_interval ha hη hlt hLU x
    obtain ⟨z,hz,hbad⟩ := ih y hlu
    refine ⟨z,⟨hLl.trans hz.1,hz.2.trans huU⟩,y,hy z hz,?_⟩
    simpa [Function.iterate_succ_apply, ← hw] using hbad

theorem upperRisk_mono {a η z c C : ℝ} (h : c ≤ C) {n : ℕ} (tree : Strategy n)
    (hr : upperRisk a η z c tree) : upperRisk a η z C tree := by
  induction tree with
  | report out => exact hr.trans h
  | query x next ih => exact fun y hy ↦ ih y (hr y hy)

theorem minimax_upper {a η : ℝ} (hη : 0 ≤ η) (hlt : η < 1) (n : ℕ) {L U : ℝ}
    (hLU : L ≤ U) :
    ∃ tree : Strategy n, ∀ z ∈ Set.Icc L U,
      upperRisk a η z (((width a η)^[n] (U-L))/2) tree := by
  classical
  induction n generalizing L U with
  | zero =>
    refine ⟨.report ((L+U)/2), fun z hz ↦ ?_⟩
    change |(L+U)/2-z| ≤ (U-L)/2
    obtain ⟨_, _⟩ := hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | succ n ih =>
    let x := (L+U)/2
    let S := fun y ↦ Set.Icc L U ∩ {z | possible a η x y z}
    have hcomp (y : ℝ) : IsCompact (S y) := by
      apply isCompact_Icc.inter_right
      exact isClosed_le (by fun_prop) (by fun_prop)
    have hbranch (y : ℝ) : ∃ t : Strategy n, ∀ z ∈ S y,
        upperRisk a η z (((width a η)^[n+1] (U-L))/2) t := by
      by_cases hs : (S y).Nonempty
      · obtain ⟨l,hl⟩ := (hcomp y).exists_isLeast hs
        obtain ⟨u,hu⟩ := (hcomp y).exists_isGreatest hs
        have hlu := hl.2 hu.1
        have hw := midpoint_upper hη hlt hlu hl.1.1 hu.1.1 hl.1.2 hu.1.2
        obtain ⟨t, ht⟩ := ih hlu
        refine ⟨t, fun z hz ↦ upperRisk_mono ?_ t (ht z ⟨hl.2 hz,hu.2 hz⟩)⟩
        rw [Function.iterate_succ_apply]
        exact div_le_div_of_nonneg_right (((width_mono hη).iterate n) hw) (by norm_num)
      · obtain ⟨t,_⟩ := ih hLU
        exact ⟨t,fun z hz ↦ (hs ⟨z,hz⟩).elim⟩
    choose trees htrees using hbranch
    exact ⟨.query x trees, fun z hz y hy ↦ htrees y z ⟨hz,hy⟩⟩

end
end AcceleratedGN.Interval
