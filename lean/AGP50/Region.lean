module

public import AGP50.RegionDefs
public import Mathlib.Tactic

/-!
# The region of the corner list is the union of the rectangles

`filled_eq : P.filled = Region`, where `P.filled` is the definition of the independent
specification (boundary plus the bounded components of its complement).
-/

@[expose] public section

namespace AGP50

open ArtGallery

/-! ## Boxes -/

/-- `a` is contained in `b` (rational test). -/
def Box.Le (a b : Box) : Prop := b.x0 ≤ a.x0 ∧ a.x1 ≤ b.x1 ∧ b.lo ≤ a.lo ∧ a.hi ≤ b.hi

instance (a b : Box) : Decidable (a.Le b) := by unfold Box.Le; infer_instance

/-- `a` has no point (rational test). -/
def Box.Empty (a : Box) : Prop := a.x1 < a.x0 ∨ a.hi < a.lo

instance (a : Box) : Decidable a.Empty := by unfold Box.Empty; infer_instance

theorem Box.Le.mem {a b : Box} (h : a.Le b) {p : Point} (hp : a.Mem p) : b.Mem p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have h1' : (b.x0 : ℝ) ≤ a.x0 := by exact_mod_cast h1
  have h2' : (a.x1 : ℝ) ≤ b.x1 := by exact_mod_cast h2
  have h3' : (b.lo : ℝ) ≤ a.lo := by exact_mod_cast h3
  have h4' : (a.hi : ℝ) ≤ b.hi := by exact_mod_cast h4
  exact ⟨h1'.trans p1, p2.trans h2', h3'.trans p3, p4.trans h4'⟩

theorem Box.Empty.not_mem {a : Box} (h : a.Empty) {p : Point} (hp : a.Mem p) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  rcases h with h | h
  · have : (a.x1 : ℝ) < a.x0 := by exact_mod_cast h
    linarith
  · have : (a.hi : ℝ) < a.lo := by exact_mod_cast h
    linarith

/-- Intersection of two boxes. -/
def Box.inter (a b : Box) : Box := ⟨max a.x0 b.x0, min a.x1 b.x1, max a.lo b.lo, min a.hi b.hi⟩

theorem inter_mem {a b : Box} {p : Point} (ha : a.Mem p) (hb : b.Mem p) : (a.inter b).Mem p := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  simp only [Box.inter, Box.Mem, Rat.cast_min, Rat.cast_max]
  exact ⟨max_le a1 b1, le_min a2 b2, max_le a3 b3, le_min a4 b4⟩

/-! ## The corner list -/

/-- Corner `i` as a pair of rational numbers. -/
def cq (i : ℕ) : ℚ × ℚ := corners.getD i (0, 0)

theorem P_n : P.n = 50 := by
  simp [P, Polygon.n, corners]

theorem P_vtx (i : ℕ) : P.vtx i = ratPoint (cq i) := by
  have h0 : ((0, 0) : Point) = ratPoint (0, 0) := by simp [ratPoint]
  unfold P Polygon.vtx cq
  rw [h0]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases corners[i]? <;> simp

/-- The bounding box of the segment between two rational points. -/
def segBox (a b : ℚ × ℚ) : Box := ⟨min a.1 b.1, max a.1 b.1, min a.2 b.2, max a.2 b.2⟩

/-- The bounding box of edge `i`. -/
def edgeBox (i : ℕ) : Box := segBox (cq i) (cq ((i + 1) % 50))

theorem mem_segBox {a b : ℚ × ℚ} {p : Point} (h : p ∈ ArtGallery.segment (ratPoint a) (ratPoint b)) :
    (segBox a b).Mem p := by
  obtain ⟨t, t0, t1, rfl⟩ := h
  simp only [segBox, Box.Mem, ratPoint, Rat.cast_min, Rat.cast_max]
  have key : ∀ u v : ℝ, min u v ≤ u + t * (v - u) ∧ u + t * (v - u) ≤ max u v := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> nlinarith
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> nlinarith
  exact ⟨(key _ _).1, (key _ _).2, (key _ _).1, (key _ _).2⟩

theorem segBox_mem {a b : ℚ × ℚ} (hab : a.1 = b.1 ∨ a.2 = b.2) {p : Point}
    (h : (segBox a b).Mem p) : p ∈ ArtGallery.segment (ratPoint a) (ratPoint b) := by
  have key : ∀ u v w : ℝ, min u v ≤ w → w ≤ max u v → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = u + t * (v - u) := by
    intro u v w h1 h2
    rcases eq_or_ne u v with rfl | hne
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [min_self] at h1; rw [max_self] at h2; linarith
    · have hd : v - u ≠ 0 := sub_ne_zero.2 hne.symm
      refine ⟨(w - u) / (v - u), ?_, ?_, by field_simp; ring⟩
      · rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left h.le] at h1; exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left h.le] at h2; exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne hne with h | h
        · rw [max_eq_right h.le] at h2; rw [div_le_one (by linarith)]; linarith
        · rw [min_eq_right h.le] at h1; rw [div_le_one_of_neg (by linarith)]; linarith
  obtain ⟨p1, p2, p3, p4⟩ := h
  simp only [segBox, Rat.cast_min, Rat.cast_max] at p1 p2 p3 p4
  rcases hab with hab | hab
  · obtain ⟨t, t0, t1, ht⟩ := key _ _ _ p3 p4
    refine ⟨t, t0, t1, Prod.ext ?_ ht⟩
    simp only [ratPoint, hab, min_self, max_self] at *
    linarith
  · obtain ⟨t, t0, t1, ht⟩ := key _ _ _ p1 p2
    refine ⟨t, t0, t1, Prod.ext ht ?_⟩
    simp only [ratPoint, hab, min_self, max_self] at *
    linarith

theorem axis_parallel : ∀ i ∈ List.range 50,
    (cq i).1 = (cq ((i + 1) % 50)).1 ∨ (cq i).2 = (cq ((i + 1) % 50)).2 := by decide +kernel

theorem mem_edge {i : ℕ} (hi : i < 50) {p : Point} : p ∈ P.edge i ↔ (edgeBox i).Mem p := by
  unfold Polygon.edge
  rw [P_n, P_vtx, P_vtx]
  exact ⟨mem_segBox, segBox_mem (axis_parallel i (List.mem_range.2 hi))⟩

/-! ## Rational checks -/

theorem check_edges : ∀ i ∈ List.range 50, ∃ r ∈ rects, (edgeBox i).Le r := by decide +kernel

theorem check_slabs : ∀ s ∈ slabs, ∃ r ∈ rects, s.Le r := by decide +kernel

theorem check_zero : ∀ r ∈ rects, r.lo ≤ 0 ∧ 0 ≤ r.hi := by decide +kernel

theorem check_bound : ∀ r ∈ rects, r.Le ⟨-49/2, 93/4, -45/4, 3130918/133925⟩ := by decide +kernel

/-- A rectangle meets the closed half-strip above a slab only in points of one edge. -/
theorem check_top : ∀ r ∈ rects, ∀ s ∈ slabs, (r.inter ⟨s.x0, s.x1, s.hi, 24⟩).Empty ∨
    ∃ i ∈ List.range 50, (r.inter ⟨s.x0, s.x1, s.hi, 24⟩).Le (edgeBox i) := by decide +kernel

theorem check_bot : ∀ r ∈ rects, ∀ s ∈ slabs, (r.inter ⟨s.x0, s.x1, -12, s.lo⟩).Empty ∨
    ∃ i ∈ List.range 50, (r.inter ⟨s.x0, s.x1, -12, s.lo⟩).Le (edgeBox i) := by decide +kernel

theorem check_left : ∀ r ∈ rects, (r.inter ⟨-25, -49/2, -12, 24⟩).Empty ∨
    ∃ i ∈ List.range 50, (r.inter ⟨-25, -49/2, -12, 24⟩).Le (edgeBox i) := by decide +kernel

theorem check_right : ∀ r ∈ rects, (r.inter ⟨93/4, 24, -12, 24⟩).Empty ∨
    ∃ i ∈ List.range 50, (r.inter ⟨93/4, 24, -12, 24⟩).Le (edgeBox i) := by decide +kernel

/-- Consecutive slabs share an abscissa, from `a` to `b`. -/
def chainFrom : ℚ → List Box → ℚ → Prop
  | a, [], b => a = b
  | a, s :: l, b => s.x0 = a ∧ chainFrom s.x1 l b

instance : ∀ (a : ℚ) (l : List Box) (b : ℚ), Decidable (chainFrom a l b)
  | a, [], b => inferInstanceAs (Decidable (a = b))
  | a, s :: l, b => by
      have := instDecidableChainFrom s.x1 l b
      exact inferInstanceAs (Decidable (s.x0 = a ∧ chainFrom s.x1 l b))

theorem check_chain : chainFrom (-49/2) slabs (93/4) := by decide +kernel

theorem exists_slab : ∀ (l : List Box) (a b : ℚ) (x : ℝ), chainFrom a l b → (a : ℝ) < x → x ≤ b →
    ∃ s ∈ l, (s.x0 : ℝ) ≤ x ∧ x ≤ s.x1
  | [], a, b, x, h, h1, h2 => by
      have : a = b := h
      subst this; exact absurd h2 (not_le.2 h1)
  | s :: l, a, b, x, h, h1, h2 => by
      obtain ⟨h3, h4⟩ := h
      rcases le_or_gt x s.x1 with h5 | h5
      · exact ⟨s, by simp, by rw [h3]; exact h1.le, h5⟩
      · obtain ⟨u, hu, hu2⟩ := exists_slab l s.x1 b x h4 h5 h2
        exact ⟨u, by simp [hu], hu2⟩

end AGP50
