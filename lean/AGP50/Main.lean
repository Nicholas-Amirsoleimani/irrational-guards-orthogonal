module

public import AGP50.SimplePoly
public import AGP50.Unique
public import AGP50.CoverData
public import Mathlib.Analysis.Convex.Segment

/-!
# Main theorems

All statements use only the definitions of `Spec.lean` (copied from an independent specification:
simple polygon given by its corner list, closed region, visibility, guard set) and of `Defs.lean`
(the 50 corners and the three guards).
-/

@[expose] public section

namespace AGP50

open ArtGallery Set

/-! ## The cover -/

theorem exists_slab_le {l : List Box} {a b : ℚ} {x : ℝ} (h : chainFrom a l b) (hab : a < b)
    (h1 : (a : ℝ) ≤ x) (h2 : x ≤ b) : ∃ s ∈ l, (s.x0 : ℝ) ≤ x ∧ x ≤ s.x1 := by
  rcases h1.lt_or_eq with h3 | h3
  · exact exists_slab l a b x h h3 h2
  · -- `x = a`: take a slightly larger abscissa in the first slab with positive width
    subst h3
    induction l generalizing a with
    | nil => exact absurd (show a = b from h) hab.ne
    | cons s l ih =>
      obtain ⟨h4, h5⟩ := h
      by_cases h6 : (a : ℝ) ≤ s.x1
      · exact ⟨s, by simp, by rw [h4], h6⟩
      · -- impossible for the slabs used here, but harmless: walk on
        push Not at h6
        obtain ⟨u, hu, hu2⟩ := exists_slab l s.x1 b a h5 h6 h2
        exact ⟨u, by simp [hu], hu2⟩

/-- The slabs whose abscissas lie in those of `r`. -/
def slabsIn (r : Box) : List Box := slabs.filter fun s => decide (r.x0 ≤ s.x0) && decide (s.x1 ≤ r.x1)

theorem check_rects : ∀ r ∈ rects, r.x0 < r.x1 ∧ chainFrom r.x0 (slabsIn r) r.x1 ∧
    ∀ s ∈ slabsIn r, s.lo ≤ r.lo ∧ r.hi ≤ s.hi := by decide +kernel

theorem Region_slab {p : Point} (hp : p ∈ Region) : ∃ s ∈ slabs, s.Mem p := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := hp
  obtain ⟨c0, c1, c2⟩ := check_rects r hr
  obtain ⟨s, hs, s1, s2⟩ := exists_slab_le c1 c0 h1 h2
  obtain ⟨c3, c4⟩ := c2 s hs
  exact ⟨s, (List.mem_filter.1 hs).1, s1, s2, (Rat.cast_le.2 c3).trans h3, h4.trans (Rat.cast_le.2 c4)⟩

theorem guard5_val (k : ℕ) : (guard5 k).val = guardL ∨ (guard5 k).val = guardM ∨
    (guard5 k).val = guardR := by
  match k with
  | 0 => left; simp only [guard5, Pt5.val, Q5.val, guardL]; ext <;> push_cast <;> ring
  | 1 => right; left; simp only [guard5, Pt5.val, Q5.val, guardM]; ext <;> push_cast <;> ring
  | (n + 2) => right; right; simp only [guard5, Pt5.val, Q5.val, guardR]; ext <;> push_cast <;> ring

/-- Every point of the region is seen by one of the three guards. -/
theorem region_seen {p : Point} (hp : p ∈ Region) :
    ArtGallery.segment guardL p ⊆ Region ∨ ArtGallery.segment guardM p ⊆ Region ∨
      ArtGallery.segment guardR p ⊆ Region := by
  obtain ⟨s, hs, hsp⟩ := Region_slab hp
  have hs' := hs
  rw [coverData_slabs] at hs'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨k, hk⟩ := slabCheck_sound hs (coverData_ok e he) hsp
  rcases guard5_val k with h | h | h <;> rw [h] at hk
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hk)

/-! ## The three guards are different, and none is rational -/

theorem guardL_irrational : ¬ IsRationalPoint guardL := by
  rintro ⟨a, b, h⟩
  have := congrArg Prod.snd h
  simp only [guardL] at this
  exact not_rat (a := -2) (b := 4/5) (c := b) (by norm_num) (by push_cast; exact this)

theorem guardM_irrational : ¬ IsRationalPoint guardM := by
  rintro ⟨a, b, h⟩
  have := congrArg Prod.snd h
  simp only [guardM] at this
  exact not_rat (a := -19/4) (b := 3) (c := b) (by norm_num) (by push_cast; exact this)

theorem guardR_irrational : ¬ IsRationalPoint guardR := by
  rintro ⟨a, b, h⟩
  have := congrArg Prod.snd h
  simp only [guardR] at this
  exact not_rat (a := 11/4) (b := -3/5) (c := b) (by norm_num) (by push_cast; linarith)

theorem guards_card : ({guardL, guardM, guardR} : Finset Point).card = 3 := by
  have h1 := sqrt5_lo
  have h2 := sqrt5_hi
  refine Finset.card_eq_three.2 ⟨guardL, guardM, guardR, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
    have := congrArg Prod.fst h <;> simp only [guardL, guardM, guardR] at this <;> linarith

/-! ## Main theorems -/

/-- The specification's segment is Mathlib's segment. -/
theorem segment_eq (a b : Point) : ArtGallery.segment a b = _root_.segment ℝ a b := by
  rw [segment_eq_image']
  ext p
  constructor
  · rintro ⟨t, t0, t1, rfl⟩
    exact ⟨t, ⟨t0, t1⟩, rfl⟩
  · rintro ⟨t, ⟨t0, t1⟩, rfl⟩
    exact ⟨t, t0, t1, rfl⟩

theorem cov_of_guardSet {G : Finset Point} (h : P.IsGuardSet (G : Set Point)) : Cov G := by
  intro p hp
  obtain ⟨-, h⟩ := h
  rw [filled_eq] at h
  obtain ⟨g, hg, hs⟩ := h p hp
  unfold Polygon.Sees at hs
  rw [filled_eq] at hs
  exact ⟨g, hg, hs⟩

/-- `P` is a simple rectilinear polygon with 50 rational corners, each a true corner. -/
theorem P_polygon : P.Simple ∧ P.Orthogonal ∧ P.n = 50 ∧ TrueCorners P ∧
    (∀ v ∈ P.vertices, IsRationalPoint v) := by
  refine ⟨P_simple, P_orthogonal, P_n, P_true_corners, ?_⟩
  intro v hv
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hv
  exact ⟨q.1, q.2, rfl⟩

/-- The three guards form a guard set of `P`. -/
theorem P_covered : P.IsGuardSet (({guardL, guardM, guardR} : Finset Point) : Set Point) := by
  have seen : ∀ p ∈ Region, ∃ g ∈ (({guardL, guardM, guardR} : Finset Point) : Set Point),
      ArtGallery.segment g p ⊆ Region := by
    intro p hp
    rcases region_seen hp with h | h | h
    · exact ⟨guardL, by simp, h⟩
    · exact ⟨guardM, by simp, h⟩
    · exact ⟨guardR, by simp, h⟩
  constructor
  · -- a guard outside the region would see nothing, and two guards would do
    rw [filled_eq]
    intro g hg
    by_contra hn
    have hg' : g ∈ ({guardL, guardM, guardR} : Finset Point) := Finset.mem_coe.1 hg
    have hc : Cov (({guardL, guardM, guardR} : Finset Point).erase g) := by
      intro p hp
      obtain ⟨g', hg1, h⟩ := seen p hp
      refine ⟨g', Finset.mem_erase.2 ⟨?_, Finset.mem_coe.1 hg1⟩, h⟩
      rintro rfl
      exact hn (self_mem h)
    have h3 := three_le_card hc
    have h4 := Finset.card_erase_lt_of_mem hg'
    rw [guards_card] at h4
    omega
  · intro p hp
    rw [filled_eq] at hp
    obtain ⟨g, hg, h⟩ := seen p hp
    refine ⟨g, hg, ?_⟩
    unfold Polygon.Sees
    rw [filled_eq]; exact h

/-- Every guard set of `P` has at least three guards. -/
theorem P_not_two (G : Finset Point) (h : P.IsGuardSet (G : Set Point)) : 3 ≤ G.card :=
  three_le_card (cov_of_guardSet h)

/-- **Uniqueness.**  The guard sets of `P` with at most three guards are exactly one: the three
points `(-45/2, -2 + (4/5)√5)`, `(17/4 - (11/4)√5, -19/4 + 3√5)`, `(43/2, 11/4 - (3/5)√5)`. -/
theorem P_unique (G : Finset Point) :
    (P.IsGuardSet (G : Set Point) ∧ G.card ≤ 3) ↔ G = {guardL, guardM, guardR} := by
  constructor
  · rintro ⟨h, hc⟩
    exact cover_unique (cov_of_guardSet h) hc
  · rintro rfl
    exact ⟨P_covered, guards_card.le⟩

/-- **No rational cover.**  In a guard set of `P` with at most three guards no guard has two rational
coordinates. -/
theorem P_no_rational (G : Finset Point) (h : P.IsGuardSet (G : Set Point)) (hc : G.card ≤ 3) :
    ∀ g ∈ G, ¬ IsRationalPoint g := by
  have := (P_unique G).1 ⟨h, hc⟩
  subst this
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact guardL_irrational
  · exact guardM_irrational
  · exact guardR_irrational

/-- **Summary.**  There is a simple rectilinear polygon with 50 rational corners that has exactly one
guard set with three guards, none with fewer, and no guard set of three rational points. -/
theorem exists_rectilinear_polygon_with_irrational_guards :
    ∃ Q : Polygon, Q.Simple ∧ Q.Orthogonal ∧ Q.n = 50 ∧ TrueCorners Q ∧
      (∀ v ∈ Q.vertices, IsRationalPoint v) ∧
      (∃! G : Finset Point, G.card = 3 ∧ Q.IsGuardSet (G : Set Point)) ∧
      (∀ k < 3, ¬ Q.HasGuardSetOfCard k) ∧
      ¬ ∃ G : Finset Point, G.card = 3 ∧ Q.IsGuardSet (G : Set Point) ∧ ∀ g ∈ G, IsRationalPoint g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := P_polygon
  refine ⟨P, h1, h2, h3, h4, h5, ⟨{guardL, guardM, guardR}, ⟨guards_card, P_covered⟩, ?_⟩, ?_, ?_⟩
  · rintro G ⟨hc, h⟩
    exact (P_unique G).1 ⟨h, hc.le⟩
  · rintro k hk ⟨G, hc, h⟩
    have := P_not_two G h
    omega
  · rintro ⟨G, hc, h, hr⟩
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < G.card by omega)
    exact P_no_rational G h hc.le g hg (hr g hg)

end AGP50
