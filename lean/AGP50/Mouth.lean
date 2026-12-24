module

public import AGP50.RegionEq

/-!
# The mouth lemma

If the segment from a guard `g` to a point `u` of a pocket or slot lies in the region, it passes on
the hall side of the pocket's corner on the guard's side.
-/

@[expose] public section

namespace AGP50

open ArtGallery Set Filter Topology

/-- The strip of width `δ` behind the corner `(cx, cy)`, on the side `sx` of the guard and on the
side `sy` of the pocket, misses the rectangle `r` (rational test). -/
def Clear (cx cy δ sx sy : ℚ) (r : Box) : Prop :=
  (sx * (cx - r.x0) ≤ 0 ∧ sx * (cx - r.x1) ≤ 0) ∨ (δ ≤ sx * (cx - r.x0) ∧ δ ≤ sx * (cx - r.x1)) ∨
    (sy * (r.lo - cy) ≤ 0 ∧ sy * (r.hi - cy) ≤ 0)

instance (cx cy δ sx sy : ℚ) (r : Box) : Decidable (Clear cx cy δ sx sy r) := by
  unfold Clear; infer_instance

theorem Clear.not_mem {cx cy δ sx sy : ℚ} (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    {r : Box} (h : Clear cx cy δ sx sy r) {p : Point} (hp : r.Mem p)
    (h1 : 0 < (sx : ℝ) * (cx - p.1)) (h2 : (sx : ℝ) * (cx - p.1) < δ)
    (h3 : 0 < (sy : ℝ) * (p.2 - cy)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have a' : (sx : ℝ) * (cx - r.x0) ≤ 0 := by exact_mod_cast a
    have b' : (sx : ℝ) * (cx - r.x1) ≤ 0 := by exact_mod_cast b
    rcases hsx with rfl | rfl <;> push_cast at * <;> linarith
  · have a' : (δ : ℝ) ≤ (sx : ℝ) * (cx - r.x0) := by exact_mod_cast a
    have b' : (δ : ℝ) ≤ (sx : ℝ) * (cx - r.x1) := by exact_mod_cast b
    rcases hsx with rfl | rfl <;> push_cast at * <;> linarith
  · have a' : (sy : ℝ) * (r.lo - cy) ≤ 0 := by exact_mod_cast a
    have b' : (sy : ℝ) * (r.hi - cy) ≤ 0 := by exact_mod_cast b
    rcases hsy with rfl | rfl <;> push_cast at * <;> linarith

/-- **Mouth lemma.**  `sx * (cx - g.1) > 0` is the horizontal distance of the guard from the corner,
`sx * (u.1 - cx) ≥ 0` the distance of the seen point behind the corner, `sy * (cy - g.2)` the
distance of the guard from the mouth level and `sy * (u.2 - cy)` the depth of the seen point. -/
theorem mouth (cx cy δ sx sy : ℚ) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hδ : 0 < δ)
    (hc : ∀ r ∈ rects, Clear cx cy δ sx sy r) {g u : Point}
    (h : ArtGallery.segment g u ⊆ Region) (hg : 0 < (sx : ℝ) * (cx - g.1))
    (hu : 0 ≤ (sx : ℝ) * (u.1 - cx)) :
    ((sy : ℝ) * (u.2 - cy)) * (sx * (cx - g.1)) ≤ (sy * (cy - g.2)) * (sx * (u.1 - cx)) := by
  by_contra hcon
  push Not at hcon
  set a : ℝ := sx * (cx - g.1) with ha
  set b : ℝ := sx * (u.1 - cx) with hb
  have hw : 0 < a + b := by linarith
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  -- the parameter at which the segment reaches the abscissa of the corner
  set t0 : ℝ := a / (a + b) with ht0
  have t0p : 0 < t0 := div_pos hg hw
  have t01 : t0 ≤ 1 := by rw [ht0, div_le_one hw]; linarith
  have e0 : t0 * (a + b) = a := div_mul_cancel₀ _ hw.ne'
  have hpos : 0 < (sy : ℝ) * (g.2 + t0 * (u.2 - g.2) - cy) := by
    have h1 : (sy : ℝ) * (g.2 + t0 * (u.2 - g.2) - cy) * (a + b)
        = (sy * (u.2 - cy)) * a - (sy * (cy - g.2)) * b := by
      linear_combination (sy : ℝ) * (u.2 - g.2) * e0
    refine pos_of_mul_pos_left ?_ hw.le
    rw [h1]; linarith
  have c1 : Continuous fun t : ℝ => (sy : ℝ) * (g.2 + t * (u.2 - g.2) - cy) := by fun_prop
  have c2 : Continuous fun t : ℝ => a - t * (a + b) := by fun_prop
  have e1 : ∀ᶠ t in 𝓝[<] t0, 0 < (sy : ℝ) * (g.2 + t * (u.2 - g.2) - cy) :=
    (c1.tendsto t0).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hpos)
  have e2 : ∀ᶠ t in 𝓝[<] t0, a - t * (a + b) < δ := by
    have : a - t0 * (a + b) < δ := by rw [e0]; linarith
    exact (c2.tendsto t0).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds this)
  have e3 : ∀ᶠ t in 𝓝[<] t0, 0 < t := nhdsWithin_le_nhds (lt_mem_nhds t0p)
  have e4 : ∀ᶠ t in 𝓝[<] t0, t < t0 := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have hmem : ((g.1 + t * (u.1 - g.1), g.2 + t * (u.2 - g.2)) : Point) ∈ Region :=
    h ⟨t, h3.le, by linarith, rfl⟩
  obtain ⟨r, hr, hp⟩ := hmem
  have hx : (sx : ℝ) * (cx - (g.1 + t * (u.1 - g.1))) = a - t * (a + b) := by
    rw [ha, hb]; ring
  refine (hc r hr).not_mem hsx hsy hp ?_ ?_ h1
  · simp only [hx]
    have : t * (a + b) < t0 * (a + b) := mul_lt_mul_of_pos_right h4 hw
    linarith
  · simp only [hx]; exact h2

/-! ## The eighteen corners that are used -/

theorem clear_al : ∀ r ∈ rects, Clear (-45/2) (23/2) (1/1000) (-1) 1 r := by decide +kernel
theorem clear_bl : ∀ r ∈ rects, Clear (-45/2) (-27/5) (1/1000) 1 (-1) r := by decide +kernel
theorem clear_bl' : ∀ r ∈ rects, Clear (-112/5) (-27/5) (1/1000) (-1) (-1) r := by decide +kernel
theorem clear_ar : ∀ r ∈ rects, Clear (43/2) (29/4) (1/1000) 1 1 r := by decide +kernel
theorem clear_br : ∀ r ∈ rects, Clear (43/2) (-37/4) (1/1000) (-1) (-1) r := by decide +kernel
theorem clear_br' : ∀ r ∈ rects, Clear (107/5) (-37/4) (1/1000) 1 (-1) r := by decide +kernel
theorem clear_wl : ∀ r ∈ rects, Clear (-11/5) (47/5) (1/1000) 1 1 r := by decide +kernel
theorem clear_wr : ∀ r ∈ rects, Clear (-8/5) (47/5) (1/1000) (-1) 1 r := by decide +kernel

theorem clear_T1l : ∀ r ∈ rects, Clear (-6097721/280400) (23/2) (1/1000) 1 1 r := by decide +kernel
theorem clear_T1r : ∀ r ∈ rects, Clear (-52/5) (23/2) (1/1000) (-1) 1 r := by decide +kernel
theorem clear_LBl : ∀ r ∈ rects, Clear (-84577/6484) (-27/5) (1/1000) 1 (-1) r := by decide +kernel
theorem clear_LBr : ∀ r ∈ rects, Clear (-43/5) (-27/5) (1/1000) (-1) (-1) r := by decide +kernel
theorem clear_T0l : ∀ r ∈ rects, Clear (-37409/8564) (47/5) (1/1000) 1 1 r := by decide +kernel
theorem clear_T0r : ∀ r ∈ rects, Clear (-14/5) (47/5) (1/1000) (-1) 1 r := by decide +kernel
theorem clear_RTl : ∀ r ∈ rects, Clear (7/4) (29/4) (1/1000) 1 1 r := by decide +kernel
theorem clear_RTr : ∀ r ∈ rects, Clear (1195/88) (29/4) (1/1000) (-1) 1 r := by decide +kernel
theorem clear_RBl : ∀ r ∈ rects, Clear 8 (-37/4) (1/1000) 1 (-1) r := by decide +kernel
theorem clear_RBr : ∀ r ∈ rects, Clear (118/11) (-37/4) (1/1000) (-1) (-1) r := by decide +kernel

end AGP50
