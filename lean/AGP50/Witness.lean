module

public import AGP50.Mouth

/-!
# Step 1: six witness points and the three guards' places
-/

@[expose] public section

namespace AGP50

open ArtGallery Set

variable {g : Point}

theorem self_mem {S : Set Point} {g u : Point} (h : ArtGallery.segment g u ⊆ S) : g ∈ S :=
  h ⟨0, le_rfl, zero_le_one, by simp⟩

/-- `a_l = (-45/2, 27/2)` is seen only from `x ≤ -45/2`. -/
theorem see_al (h : ArtGallery.segment g (-45/2, 27/2) ⊆ Region) : g.1 ≤ -45/2 := by
  by_contra hc; push Not at hc
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_al h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

/-- `b_l = (-45/2, -37/5)` is seen only from `-45/2 ≤ x ≤ -20`. -/
theorem see_bl (h : ArtGallery.segment g (-45/2, -37/5) ⊆ Region) : -45/2 ≤ g.1 ∧ g.1 ≤ -20 := by
  obtain ⟨-, -, b1, b2⟩ := Region_bound (self_mem h)
  constructor
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_bl h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_bl' h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith

/-- `a_r = (43/2, 37/4)` is seen only from `x ≥ 43/2`. -/
theorem see_ar (h : ArtGallery.segment g (43/2, 37/4) ⊆ Region) : 43/2 ≤ g.1 := by
  by_contra hc; push Not at hc
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_ar h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

/-- `b_r = (43/2, -45/4)` is seen only from `19 ≤ x ≤ 43/2`. -/
theorem see_br (h : ArtGallery.segment g (43/2, -45/4) ⊆ Region) : 19 ≤ g.1 ∧ g.1 ≤ 43/2 := by
  obtain ⟨-, -, b1, b2⟩ := Region_bound (self_mem h)
  constructor
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_br' h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_br h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith

/-- `a_1 = (-11/5, 57/5)` is seen only from `-11/5 ≤ x ≤ 5`. -/
theorem see_a1 (h : ArtGallery.segment g (-11/5, 57/5) ⊆ Region) : -11/5 ≤ g.1 ∧ g.1 ≤ 5 := by
  obtain ⟨-, -, b1, b2⟩ := Region_bound (self_mem h)
  constructor
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_wl h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_wr h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith

/-- `a_2 = (-8/5, 57/5)` is seen only from `-9 ≤ x ≤ -8/5`. -/
theorem see_a2 (h : ArtGallery.segment g (-8/5, 57/5) ⊆ Region) : -9 ≤ g.1 ∧ g.1 ≤ -8/5 := by
  obtain ⟨-, -, b1, b2⟩ := Region_bound (self_mem h)
  constructor
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_wl h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith
  · by_contra hc; push Not at hc
    have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_wr h
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; linarith

/-- Rational test that a rational point lies in the region. -/
theorem rat_mem (a b : ℚ) (h : ∃ r ∈ rects, r.x0 ≤ a ∧ a ≤ r.x1 ∧ r.lo ≤ b ∧ b ≤ r.hi) :
    (((a : ℝ), (b : ℝ)) : Point) ∈ Region := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h
  exact ⟨r, hr, Rat.cast_le.2 h1, Rat.cast_le.2 h2, Rat.cast_le.2 h3, Rat.cast_le.2 h4⟩

/-- `G` sees every point of the region. -/
def Cov (G : Finset Point) : Prop := ∀ p ∈ Region, ∃ g ∈ G, ArtGallery.segment g p ⊆ Region

/-- **Step 1.**  A cover contains three different guards, one for each of `a_l`, `a_1`, `a_r`. -/
theorem three_guards {G : Finset Point} (hG : Cov G) :
    ∃ l ∈ G, ∃ m ∈ G, ∃ r ∈ G, l.1 ≤ -45/2 ∧ (-11/5 ≤ m.1 ∧ m.1 ≤ 5) ∧ 43/2 ≤ r.1 := by
  have m1 : ((-45/2, 27/2) : Point) ∈ Region := by
    have := rat_mem (-45/2) (27/2) (by decide +kernel); push_cast at this; exact this
  have m2 : ((-11/5, 57/5) : Point) ∈ Region := by
    have := rat_mem (-11/5) (57/5) (by decide +kernel); push_cast at this; exact this
  have m3 : ((43/2, 37/4) : Point) ∈ Region := by
    have := rat_mem (43/2) (37/4) (by decide +kernel); push_cast at this; exact this
  obtain ⟨l, hl, sl⟩ := hG _ m1
  obtain ⟨m, hm, sm⟩ := hG _ m2
  obtain ⟨r, hr, sr⟩ := hG _ m3
  exact ⟨l, hl, m, hm, r, hr, see_al sl, see_a1 sm, see_ar sr⟩

/-- A cover has at least three guards. -/
theorem three_le_card {G : Finset Point} (hG : Cov G) : 3 ≤ G.card := by
  classical
  obtain ⟨l, hl, m, hm, r, hr, h1, h2, h3⟩ := three_guards hG
  have lm : l ≠ m := by rintro rfl; linarith [h2.1]
  have lr : l ≠ r := by rintro rfl; linarith
  have mr : m ≠ r := by rintro rfl; linarith [h2.2]
  have : ({l, m, r} : Finset Point).card = 3 := Finset.card_eq_three.2 ⟨l, m, r, lm, lr, mr, rfl⟩
  rw [← this]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- **Step 1, second half.**  With at most three guards: `L` stands on `x = -45/2`, `M` between
`-11/5` and `-8/5`, `R` on `x = 43/2`, and there are no others. -/
theorem guard_places {G : Finset Point} (hG : Cov G) (hc : G.card ≤ 3) :
    ∃ l m r : Point, G = {l, m, r} ∧ l.1 = -45/2 ∧ (-11/5 ≤ m.1 ∧ m.1 ≤ -8/5) ∧ r.1 = 43/2 := by
  classical
  obtain ⟨l, hl, m, hm, r, hr, h1, h2, h3⟩ := three_guards hG
  have lm : l ≠ m := by rintro rfl; linarith [h2.1]
  have lr : l ≠ r := by rintro rfl; linarith
  have mr : m ≠ r := by rintro rfl; linarith [h2.2]
  have h3' : ({l, m, r} : Finset Point).card = 3 := Finset.card_eq_three.2 ⟨l, m, r, lm, lr, mr, rfl⟩
  have hGe : ({l, m, r} : Finset Point) = G := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [h3']; exact hc
  have hmem : ∀ g ∈ G, g = l ∨ g = m ∨ g = r := by
    intro g hg; rw [← hGe] at hg; simpa using hg
  have m1 : ((-45/2, -37/5) : Point) ∈ Region := by
    have := rat_mem (-45/2) (-37/5) (by decide +kernel); push_cast at this; exact this
  have m2 : ((-8/5, 57/5) : Point) ∈ Region := by
    have := rat_mem (-8/5) (57/5) (by decide +kernel); push_cast at this; exact this
  have m3 : ((43/2, -45/4) : Point) ∈ Region := by
    have := rat_mem (43/2) (-45/4) (by decide +kernel); push_cast at this; exact this
  obtain ⟨g1, k1, s1⟩ := hG _ m1
  obtain ⟨g2, k2, s2⟩ := hG _ m2
  obtain ⟨g3, k3, s3⟩ := hG _ m3
  have e1 := see_bl s1
  have e2 := see_a2 s2
  have e3 := see_br s3
  refine ⟨l, m, r, hGe.symm, le_antisymm h1 ?_, ⟨h2.1, ?_⟩, le_antisymm ?_ h3⟩
  · rcases hmem g1 k1 with rfl | rfl | rfl
    · exact e1.1
    · linarith [h2.1, e1.2]
    · linarith [e1.2]
  · rcases hmem g2 k2 with rfl | rfl | rfl
    · linarith [e2.1]
    · exact e2.2
    · linarith [e2.2]
  · rcases hmem g3 k3 with rfl | rfl | rfl
    · linarith [e3.1]
    · linarith [h2.2, e3.1]
    · exact e3.2

end AGP50
