module

public import AGP50.CoverCheck

/-!
# Cells on either side of the guard, strips and slabs
-/

@[expose] public section

namespace AGP50

open ArtGallery Set
open Q5

/-! ## Mirroring in the vertical axis -/

def Box.mir (b : Box) : Box := ⟨-b.x1, -b.x0, b.lo, b.hi⟩

def mirPt (p : Point) : Point := (-p.1, p.2)

def mir5 (v : Pt5) : Pt5 := (v.1.neg, v.2)

theorem Box.mir_mem {b : Box} {p : Point} : b.mir.Mem (mirPt p) ↔ b.Mem p := by
  simp only [Box.mir, Box.Mem, mirPt, Rat.cast_neg, neg_le_neg_iff]
  tauto

theorem mirPt_segment {g p q : Point} (h : q ∈ ArtGallery.segment g p) :
    mirPt q ∈ ArtGallery.segment (mirPt g) (mirPt p) := by
  obtain ⟨t, t0, t1, rfl⟩ := h
  exact ⟨t, t0, t1, by simp only [mirPt]; ext <;> simp only; ring⟩

theorem mir5_val (v : Pt5) : (mir5 v).val = mirPt v.val := by
  simp [mir5, mirPt, Pt5.val]

/-! ## Cells -/

/-- The three guards by number. -/
def guard5 : ℕ → Pt5
  | 0 => (⟨-45/2, 0⟩, ⟨-2, 4/5⟩)
  | 1 => (⟨17/4, -11/4⟩, ⟨-19/4, 3⟩)
  | _ => (⟨43/2, 0⟩, ⟨11/4, -3/5⟩)

/-- Upper side of a cell: heights at the left and at the right end, and the guard's number. -/
abbrev Cell : Type := Q5 × Q5 × ℕ

/-- A strip: its right end and its cells from bottom to top. -/
abbrev Strip : Type := Q5 × List Cell

/-- The corners of the cell between the sides `(l1, l2)` and `(u1, u2)` over `[xa, xb]`. -/
def cornersOf (xa xb l1 l2 u1 u2 : Q5) : List Pt5 := [(xa, l1), (xb, l2), (xa, u1), (xb, u2)]

def cellOK (j : Box) (k : ℕ) (xa xb l1 l2 u1 u2 : Q5) : Bool :=
  ((xa.sub (guard5 k).1).nn && rightOK slabs j (guard5 k) xa (cornersOf xa xb l1 l2 u1 u2)) ||
  (((guard5 k).1.sub xb).nn && rightOK (slabs.map Box.mir) j.mir (mir5 (guard5 k)) xb.neg
    ((cornersOf xa xb l1 l2 u1 u2).map mir5))

/-- Height at `x` of the side with heights `u` at `xa` and `v` at `xb`. -/
noncomputable def lineAt (xa xb u v x : ℝ) : ℝ := u + (x - xa) / (xb - xa) * (v - u)

theorem hull_of_cell {xa xb l1 l2 u1 u2 : Q5} {p : Point} (hab : xa.val < xb.val)
    (h1 : xa.val ≤ p.1) (h2 : p.1 ≤ xb.val) (h3 : lineAt xa.val xb.val l1.val l2.val p.1 ≤ p.2)
    (h4 : p.2 ≤ lineAt xa.val xb.val u1.val u2.val p.1) :
    InHull (cornersOf xa xb l1 l2 u1 u2) p := by
  intro α β γ h
  have a1 := h (xa, l1) (by simp [cornersOf])
  have a2 := h (xb, l2) (by simp [cornersOf])
  have a3 := h (xa, u1) (by simp [cornersOf])
  have a4 := h (xb, u2) (by simp [cornersOf])
  simp only at a1 a2 a3 a4
  unfold lineAt at h3 h4
  obtain ⟨s, hs⟩ : ∃ s, s = (p.1 - xa.val) / (xb.val - xa.val) := ⟨_, rfl⟩
  rw [← hs] at h3 h4
  have hd : 0 < xb.val - xa.val := by linarith
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hd.le
  have s1 : 0 ≤ 1 - s := by rw [hs, sub_nonneg, div_le_one hd]; linarith
  have hx : p.1 = xa.val + s * (xb.val - xa.val) := by rw [hs, div_mul_cancel₀ _ hd.ne']; ring
  have b1 : 0 ≤ α + β * p.1 + γ * (l1.val + s * (l2.val - l1.val)) := by
    have := add_nonneg (mul_nonneg s1 a1) (mul_nonneg s0 a2)
    rw [hx]; linarith
  have b2 : 0 ≤ α + β * p.1 + γ * (u1.val + s * (u2.val - u1.val)) := by
    have := add_nonneg (mul_nonneg s1 a3) (mul_nonneg s0 a4)
    rw [hx]; linarith
  rcases le_total 0 γ with hc | hc
  · have := mul_le_mul_of_nonneg_left h3 hc; linarith
  · have := mul_le_mul_of_nonpos_left h4 hc; linarith

theorem InHull.mir {vs : List Pt5} {p : Point} (h : InHull vs p) : InHull (vs.map mir5) (mirPt p) := by
  intro α β γ hv
  have := h α (-β) γ (by
    intro v hm
    have := hv (mir5 v) (List.mem_map_of_mem hm)
    simp only [mir5, val_neg] at this
    linarith)
  simp only [mirPt]; linarith

/-- Every abscissa of the region lies in a slab. -/
theorem slab_cover {x : ℝ} (h1 : -49/2 < x) (h2 : x ≤ 93/4) :
    ∃ b ∈ slabs, (b.x0 : ℝ) ≤ x ∧ x ≤ b.x1 :=
  exists_slab slabs (-49/2) (93/4) x check_chain (by push_cast; exact h1) (by push_cast; exact h2)

theorem first_slab : (⟨-49/2, -113/5, -27/5, 23/2⟩ : Box) ∈ slabs := by simp [slabs]

theorem slab_cover' {x : ℝ} (h1 : -49/2 ≤ x) (h2 : x ≤ 93/4) :
    ∃ b ∈ slabs, (b.x0 : ℝ) ≤ x ∧ x ≤ b.x1 := by
  rcases h1.lt_or_eq with h | h
  · exact slab_cover h h2
  · exact ⟨_, first_slab, by push_cast; exact h1, by rw [← h]; push_cast; norm_num⟩

theorem guard5_range (k : ℕ) : -45/2 ≤ (guard5 k).1.val ∧ (guard5 k).1.val ≤ 43/2 := by
  have h1 := sqrt5_lo
  have h2 := sqrt5_hi
  match k with
  | 0 => simp only [guard5, val]; push_cast; constructor <;> linarith
  | 1 => simp only [guard5, val]; push_cast; constructor <;> linarith
  | (n + 2) => simp only [guard5, val]; push_cast; constructor <;> linarith

theorem cellOK_sound {j : Box} (hjs : j ∈ slabs) {k : ℕ} {xa xb l1 l2 u1 u2 : Q5}
    (h : cellOK j k xa xb l1 l2 u1 u2 = true) {p : Point} (hab : xa.val < xb.val)
    (h1 : xa.val ≤ p.1) (h2 : p.1 ≤ xb.val) (h3 : lineAt xa.val xb.val l1.val l2.val p.1 ≤ p.2)
    (h4 : p.2 ≤ lineAt xa.val xb.val u1.val u2.val p.1) (hj : j.Mem p) :
    ArtGallery.segment (guard5 k).val p ⊆ Region := by
  have hH := hull_of_cell hab h1 h2 h3 h4
  obtain ⟨p1, p2, -, -⟩ := Region_bound (slab_subset hjs hj)
  obtain ⟨g1, g2⟩ := guard5_range k
  simp only [cellOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hg, h⟩ | ⟨hg, h⟩
  · have hg := nn_sound hg
    simp only [val_sub] at hg
    intro q hq
    obtain ⟨b, hb, hq⟩ := rightOK_sound h hH (by linarith) h1 hj
      (fun x hx1 hx2 => slab_cover (by linarith) (by linarith)) q hq
    rcases List.mem_cons.1 hb with rfl | hb
    · exact slab_subset hjs hq
    · exact slab_subset hb hq
  · have hg := nn_sound hg
    simp only [val_sub] at hg
    intro q hq
    have hq' := mirPt_segment hq
    rw [← mir5_val] at hq'
    obtain ⟨b, hb, hq2⟩ := rightOK_sound h hH.mir (by simp only [mir5, val_neg]; linarith)
      (by simp only [mirPt, val_neg]; linarith) (Box.mir_mem.2 hj) (by
        intro x hx1 hx2
        simp only [mir5, val_neg, mirPt] at hx1 hx2
        obtain ⟨b, hb, b1, b2⟩ := slab_cover' (x := -x) (by linarith) (by linarith)
        refine ⟨b.mir, List.mem_map_of_mem hb, ?_, ?_⟩ <;> simp only [Box.mir, Rat.cast_neg] <;>
          linarith) _ hq'
    rcases List.mem_cons.1 hb with rfl | hb
    · exact slab_subset hjs (Box.mir_mem.1 hq2)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact slab_subset hc (Box.mir_mem.1 hq2)

/-! ## Strips and slabs -/

/-- The cells of one strip, from the side `(l1, l2)` upwards to the ceiling of the slab. -/
def stackOK (j : Box) (xa xb : Q5) : Q5 → Q5 → List Cell → Bool
  | _, _, [] => false
  | l1, l2, (u1, u2, k) :: rest =>
      cellOK j k xa xb l1 l2 u1 u2 &&
        ((rest.isEmpty && (u1.sub (ofQ j.hi)).nn && (u2.sub (ofQ j.hi)).nn) ||
          stackOK j xa xb u1 u2 rest)

/-- The strips of a slab from `xa` to the right end of the slab. -/
def stripsOK (j : Box) : Q5 → List Strip → Bool
  | _, [] => false
  | xa, (xb, cells) :: rest =>
      (xb.sub xa).ps && stackOK j xa xb (ofQ j.lo) (ofQ j.lo) cells &&
        ((rest.isEmpty && (xb.sub (ofQ j.x1)).nn) || stripsOK j xb rest)

/-- The whole test for one slab. -/
def slabCheck (j : Box) (strips : List Strip) : Bool := stripsOK j (ofQ j.x0) strips

theorem lineAt_const {xa xb u x : ℝ} : lineAt xa xb u u x = u := by simp [lineAt]

theorem stackOK_sound {j : Box} (hjs : j ∈ slabs) {xa xb : Q5} (hab : xa.val < xb.val) {p : Point}
    (h1 : xa.val ≤ p.1) (h2 : p.1 ≤ xb.val) (hj : j.Mem p) :
    ∀ (cells : List Cell) (l1 l2 : Q5), stackOK j xa xb l1 l2 cells = true →
      lineAt xa.val xb.val l1.val l2.val p.1 ≤ p.2 →
      ∃ k, ArtGallery.segment (guard5 k).val p ⊆ Region
  | [], _, _, h, _ => by simp [stackOK] at h
  | (u1, u2, k) :: rest, l1, l2, h, h3 => by
      simp only [stackOK, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hc, h⟩ := h
      rcases le_total p.2 (lineAt xa.val xb.val u1.val u2.val p.1) with h4 | h4
      · exact ⟨k, cellOK_sound hjs hc hab h1 h2 h3 h4 hj⟩
      · rcases h with ⟨⟨-, t1⟩, t2⟩ | h
        · refine ⟨k, cellOK_sound hjs hc hab h1 h2 h3 ?_ hj⟩
          have t1 := nn_sound t1
          have t2 := nn_sound t2
          simp only [val_sub, val_ofQ] at t1 t2
          have hd : 0 < xb.val - xa.val := by linarith
          have s0 : 0 ≤ (p.1 - xa.val) / (xb.val - xa.val) := div_nonneg (by linarith) hd.le
          have s1 : 0 ≤ 1 - (p.1 - xa.val) / (xb.val - xa.val) := by
            rw [sub_nonneg, div_le_one hd]; linarith
          have := add_nonneg (mul_nonneg s1 t1) (mul_nonneg s0 t2)
          have := hj.2.2.2
          unfold lineAt; linarith
        · exact stackOK_sound hjs hab h1 h2 hj rest u1 u2 h h4

theorem stripsOK_sound {j : Box} (hjs : j ∈ slabs) {p : Point} (hj : j.Mem p) :
    ∀ (strips : List Strip) (xa : Q5), stripsOK j xa strips = true → xa.val ≤ p.1 →
      ∃ k, ArtGallery.segment (guard5 k).val p ⊆ Region
  | [], _, h, _ => by simp [stripsOK] at h
  | (xb, cells) :: rest, xa, h, h1 => by
      simp only [stripsOK, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hab, hc⟩, h⟩ := h
      have hab := ps_sound hab
      simp only [val_sub] at hab
      have h3 : lineAt xa.val xb.val (ofQ j.lo).val (ofQ j.lo).val p.1 ≤ p.2 := by
        rw [lineAt_const, val_ofQ]; exact hj.2.2.1
      rcases le_total p.1 xb.val with h2 | h2
      · exact stackOK_sound hjs (by linarith) h1 h2 hj cells _ _ hc h3
      · rcases h with ⟨-, h⟩ | h
        · have h := nn_sound h
          simp only [val_sub, val_ofQ] at h
          exact stackOK_sound hjs (by linarith) h1 (by linarith [hj.2.1]) hj cells _ _ hc h3
        · exact stripsOK_sound hjs hj rest xb h h2

/-- **Correctness of the test for one slab.** -/
theorem slabCheck_sound {j : Box} (hjs : j ∈ slabs) {strips : List Strip}
    (h : slabCheck j strips = true) {p : Point} (hj : j.Mem p) :
    ∃ k, ArtGallery.segment (guard5 k).val p ⊆ Region :=
  stripsOK_sound hjs hj strips _ h (by rw [val_ofQ]; exact hj.1)

end AGP50
