module

public import AGP50.Witness
public import AGP50.Core

/-!
# Steps 2 and 3: the five pockets, and uniqueness
-/

@[expose] public section

namespace AGP50

open ArtGallery Set

/-- A guard too flat for the pocket sees no point of its back wall. -/
theorem nosee {H d v z V W : ℝ} (h : H * d ≤ v * z) (z0 : 0 ≤ z) (zW : z ≤ W) (V0 : 0 ≤ V)
    (vV : v ≤ V) (hVW : V * W < H * d) : False := by
  have h1 : v * z ≤ V * z := mul_le_mul_of_nonneg_right vV z0
  have h2 : V * z ≤ V * W := mul_le_mul_of_nonneg_left zW V0
  linarith

/-- Two guards on different sides share a back wall `[l, r]` of a pocket of depth `H`. -/
theorem share {l r H vL dL vR dR : ℝ} (hH : 0 < H) (hlr : l < r) (hdL : 0 < dL) (hdR : 0 < dR)
    (cov : ∀ u, l ≤ u → u ≤ r → H * dL ≤ vL * (u - l) ∨ H * dR ≤ vR * (r - u)) :
    0 < vL ∧ 0 < vR ∧ dL / vL + dR / vR ≤ (r - l) / H := by
  have hL : H * dL ≤ vL * (r - l) := by
    rcases cov r hlr.le le_rfl with h | h
    · exact h
    · have := mul_pos hH hdR
      rw [sub_self, mul_zero] at h; linarith
  have hR : H * dR ≤ vR * (r - l) := by
    rcases cov l le_rfl hlr.le with h | h
    · have := mul_pos hH hdL
      rw [sub_self, mul_zero] at h; linarith
    · exact h
  have hlr' : 0 < r - l := by linarith
  have vLp : 0 < vL := pos_of_mul_pos_left ((mul_pos hH hdL).trans_le hL) hlr'.le
  have vRp : 0 < vR := pos_of_mul_pos_left ((mul_pos hH hdR).trans_le hR) hlr'.le
  refine ⟨vLp, vRp, ?_⟩
  rw [le_div_iff₀ hH]
  by_contra hcon; push Not at hcon
  obtain ⟨a, ha⟩ : ∃ a, a = H * dL / vL := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = H * dR / vR := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos (mul_pos hH hdL) vLp
  have hb0 : 0 < b := by rw [hb]; exact div_pos (mul_pos hH hdR) vRp
  have ha1 : a ≤ r - l := by rw [ha, div_le_iff₀ vLp]; linarith
  have hb1 : b ≤ r - l := by rw [hb, div_le_iff₀ vRp]; linarith
  have hab : r - l < a + b := by
    have : (dL / vL + dR / vR) * H = a + b := by rw [ha, hb]; ring
    linarith
  rcases cov (((l + a) + (r - b)) / 2) (by linarith) (by linarith) with h | h
  · have h1 : a ≤ ((l + a) + (r - b)) / 2 - l := by
      rw [ha, div_le_iff₀ vLp]; rw [ha] at h; linarith
    linarith
  · have h1 : b ≤ r - ((l + a) + (r - b)) / 2 := by
      rw [hb, div_le_iff₀ vRp]; rw [hb] at h; linarith
    linarith

variable {g : Point} {u : ℝ}

/-! ### The sight-line bound of each pocket, for a guard on the left and on the right -/

theorem T1_left (h : ArtGallery.segment g (u, 3130918/133925) ⊆ Region) (hg : g.1 < -6097721/280400)
    (hu : -6097721/280400 ≤ u) :
    (3130918/133925 - 23/2) * (-6097721/280400 - g.1) ≤ (23/2 - g.2) * (u - (-6097721/280400)) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_T1l h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem T1_right (h : ArtGallery.segment g (u, 3130918/133925) ⊆ Region) (hg : -52/5 < g.1)
    (hu : u ≤ -52/5) :
    (3130918/133925 - 23/2) * (g.1 - (-52/5)) ≤ (23/2 - g.2) * (-52/5 - u) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_T1r h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem T0_left (h : ArtGallery.segment g (u, 58348/5731) ⊆ Region) (hg : g.1 < -37409/8564)
    (hu : -37409/8564 ≤ u) :
    (58348/5731 - 47/5) * (-37409/8564 - g.1) ≤ (47/5 - g.2) * (u - (-37409/8564)) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_T0l h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem T0_right (h : ArtGallery.segment g (u, 58348/5731) ⊆ Region) (hg : -14/5 < g.1)
    (hu : u ≤ -14/5) :
    (58348/5731 - 47/5) * (g.1 - (-14/5)) ≤ (47/5 - g.2) * (-14/5 - u) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_T0r h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem RT_left (h : ArtGallery.segment g (u, 391/30) ⊆ Region) (hg : g.1 < 7/4) (hu : 7/4 ≤ u) :
    (391/30 - 29/4) * (7/4 - g.1) ≤ (29/4 - g.2) * (u - 7/4) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_RTl h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem RT_right (h : ArtGallery.segment g (u, 391/30) ⊆ Region) (hg : 1195/88 < g.1)
    (hu : u ≤ 1195/88) :
    (391/30 - 29/4) * (g.1 - 1195/88) ≤ (29/4 - g.2) * (1195/88 - u) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_RTr h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem LB_left (h : ArtGallery.segment g (u, -124508/17721) ⊆ Region) (hg : g.1 < -84577/6484)
    (hu : -84577/6484 ≤ u) :
    (124508/17721 - 27/5) * (-84577/6484 - g.1) ≤ (g.2 + 27/5) * (u - (-84577/6484)) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_LBl h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem LB_right (h : ArtGallery.segment g (u, -124508/17721) ⊆ Region) (hg : -43/5 < g.1)
    (hu : u ≤ -43/5) :
    (124508/17721 - 27/5) * (g.1 - (-43/5)) ≤ (g.2 + 27/5) * (-43/5 - u) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_LBr h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem RB_left (h : ArtGallery.segment g (u, -1069/100) ⊆ Region) (hg : g.1 < 8) (hu : 8 ≤ u) :
    (1069/100 - 37/4) * (8 - g.1) ≤ (g.2 + 37/4) * (u - 8) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_RBl h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

theorem RB_right (h : ArtGallery.segment g (u, -1069/100) ⊆ Region) (hg : 118/11 < g.1)
    (hu : u ≤ 118/11) :
    (1069/100 - 37/4) * (g.1 - 118/11) ≤ (g.2 + 37/4) * (118/11 - u) := by
  have := mouth _ _ _ _ _ (by decide) (by decide) (by norm_num) clear_RBr h
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at this; linarith

/-! ### The back walls lie in the region -/

theorem back_mem (r : Box) (b : ℚ) (hr : ∃ q ∈ rects, q.x0 ≤ r.x0 ∧ r.x1 ≤ q.x1 ∧ q.lo ≤ b ∧ b ≤ q.hi)
    (h1 : (r.x0 : ℝ) ≤ u) (h2 : u ≤ r.x1) : ((u, (b : ℝ)) : Point) ∈ Region := by
  obtain ⟨q, hq, a1, a2, a3, a4⟩ := hr
  exact ⟨q, hq, (Rat.cast_le.2 a1).trans h1, h2.trans (Rat.cast_le.2 a2), Rat.cast_le.2 a3,
    Rat.cast_le.2 a4⟩

theorem T1_mem (h1 : -6097721/280400 ≤ u) (h2 : u ≤ -52/5) :
    ((u, 3130918/133925) : Point) ∈ Region := by
  have := back_mem (u := u) ⟨-6097721/280400, -52/5, 0, 0⟩ (3130918/133925) (by decide +kernel)
    (by push_cast; exact h1) (by push_cast; exact h2)
  push_cast at this; exact this

theorem T0_mem (h1 : -37409/8564 ≤ u) (h2 : u ≤ -14/5) : ((u, 58348/5731) : Point) ∈ Region := by
  have := back_mem (u := u) ⟨-37409/8564, -14/5, 0, 0⟩ (58348/5731) (by decide +kernel)
    (by push_cast; exact h1) (by push_cast; exact h2)
  push_cast at this; exact this

theorem RT_mem (h1 : 7/4 ≤ u) (h2 : u ≤ 1195/88) : ((u, 391/30) : Point) ∈ Region := by
  have := back_mem (u := u) ⟨7/4, 1195/88, 0, 0⟩ (391/30) (by decide +kernel)
    (by push_cast; exact h1) (by push_cast; exact h2)
  push_cast at this; exact this

theorem LB_mem (h1 : -84577/6484 ≤ u) (h2 : u ≤ -43/5) : ((u, -124508/17721) : Point) ∈ Region := by
  have := back_mem (u := u) ⟨-84577/6484, -43/5, 0, 0⟩ (-124508/17721) (by decide +kernel)
    (by push_cast; exact h1) (by push_cast; exact h2)
  push_cast at this; exact this

theorem RB_mem (h1 : 8 ≤ u) (h2 : u ≤ 118/11) : ((u, -1069/100) : Point) ∈ Region := by
  have := back_mem (u := u) ⟨8, 118/11, 0, 0⟩ (-1069/100) (by decide +kernel)
    (by push_cast; exact h1) (by push_cast; exact h2)
  push_cast at this; exact this

/-- **Steps 2 and 3.**  A cover by at most three points is the claimed one. -/
theorem cover_unique {G : Finset Point} (hG : Cov G) (hc : G.card ≤ 3) :
    G = {guardL, guardM, guardR} := by
  obtain ⟨⟨lx, s⟩, ⟨x, y⟩, ⟨rx, e⟩, hGe, hl, ⟨hx1, hx2⟩, hr⟩ := guard_places hG hc
  simp only at hl hx1 hx2 hr
  subst hl hr
  have hmem : ∀ p ∈ Region, ArtGallery.segment (-45/2, s) p ⊆ Region ∨
      ArtGallery.segment (x, y) p ⊆ Region ∨ ArtGallery.segment (43/2, e) p ⊆ Region := by
    intro p hp
    obtain ⟨g, hg, h⟩ := hG p hp
    rw [hGe] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have inR : ((43/2, e) : Point) ∈ Region := by
    -- `R` belongs to the cover, which has three members, so it sees something; any member of `G`
    -- outside the region would see nothing
    by_contra hn
    have : Cov (G.erase (43/2, e)) := by
      intro p hp
      obtain ⟨g, hg, h⟩ := hG p hp
      refine ⟨g, Finset.mem_erase.2 ⟨?_, hg⟩, h⟩
      rintro rfl
      exact hn (self_mem h)
    have h3 := three_le_card this
    have h4 : ((43/2, e) : Point) ∈ G := by rw [hGe]; simp
    have h5 := Finset.card_erase_lt_of_mem h4
    omega
  obtain ⟨-, -, e1, -⟩ := Region_bound inR
  simp only at e1
  -- 1. pocket T1, shared by L and M
  obtain ⟨-, vy, T1⟩ := share (l := -6097721/280400) (r := -52/5) (H := 3130918/133925 - 23/2)
    (vL := 23/2 - s) (dL := -6097721/280400 - -45/2) (vR := 23/2 - y) (dR := x - (-52/5))
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
      intro u h1 h2
      rcases hmem _ (T1_mem h1 h2) with h | h | h
      · exact Or.inl (T1_left h (by norm_num) h1)
      · exact Or.inr (T1_right h (by simp only; linarith) h2)
      · exact (nosee (V := 91/4) (W := -52/5 - (-6097721/280400)) (T1_right h (by norm_num) h2)
          (by linarith) (by linarith) (by norm_num) (by simp only; linarith) (by norm_num)).elim)
  have hy2 : y ≤ 3 := by
    rcases hmem _ (T1_mem le_rfl (by norm_num)) with h | h | h
    · have := T1_left h (by norm_num) le_rfl
      norm_num at this
    · have := T1_right h (by simp only; linarith) (by norm_num)
      simp only at this; linarith
    · exact (nosee (V := 91/4) (W := -52/5 - (-6097721/280400)) (T1_right h (by norm_num) (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by simp only; linarith) (by norm_num)).elim
  -- 2. the right back corners of T0 and LB are seen by L only
  have hs2 : s ≤ 2/5 := by
    rcases hmem _ (T0_mem (by norm_num) le_rfl) with h | h | h
    · have := T0_left h (by norm_num) (by norm_num)
      simp only at this; linarith
    · have := T0_right h (by simp only; linarith) le_rfl
      simp only at this; linarith
    · have := T0_right h (by norm_num) le_rfl
      norm_num at this
  have hs1 : -39/20 ≤ s := by
    rcases hmem _ (LB_mem (by norm_num) le_rfl) with h | h | h
    · have := LB_left h (by norm_num) (by norm_num)
      simp only at this; linarith
    · have := LB_right h (by simp only; linarith) le_rfl
      simp only at this; linarith
    · have := LB_right h (by norm_num) le_rfl
      norm_num at this
  -- 3. pocket RT, shared by M and R
  have he2 : e ≤ 17/5 := by
    rcases hmem _ (RT_mem le_rfl (by norm_num)) with h | h | h
    · have := RT_left h (by norm_num) le_rfl
      norm_num at this
    · have := RT_left h (by simp only; linarith) le_rfl
      simp only at this; linarith
    · have := RT_right h (by norm_num) (by norm_num)
      simp only at this; linarith
  obtain ⟨-, -, RT⟩ := share (l := 7/4) (r := 1195/88) (H := 391/30 - 29/4)
    (vL := 29/4 - y) (dL := 7/4 - x) (vR := 29/4 - e) (dR := 43/2 - 1195/88)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by
      intro u h1 h2
      rcases hmem _ (RT_mem h1 h2) with h | h | h
      · exact (nosee (V := 46/5) (W := 1195/88 - 7/4) (RT_left h (by norm_num) h1)
          (by linarith) (by linarith) (by norm_num) (by simp only; linarith) (by norm_num)).elim
      · exact Or.inl (RT_left h (by simp only; linarith) h1)
      · exact Or.inr (RT_right h (by norm_num) h2))
  -- 4. pocket RB, shared by M and R
  obtain ⟨-, he1, RB⟩ := share (l := 8) (r := 118/11) (H := 1069/100 - 37/4)
    (vL := y + 37/4) (dL := 8 - x) (vR := e + 37/4) (dR := 43/2 - 118/11)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by
      intro u h1 h2
      rcases hmem _ (RB_mem h1 h2) with h | h | h
      · exact (nosee (V := 193/20) (W := 118/11 - 8) (RB_left h (by norm_num) h1)
          (by linarith) (by linarith) (by norm_num) (by simp only; linarith) (by norm_num)).elim
      · exact Or.inl (RB_left h (by simp only; linarith) h1)
      · exact Or.inr (RB_right h (by norm_num) h2))
  -- 5. pocket LB, shared by L and M
  obtain ⟨-, hy1, LB⟩ := share (l := -84577/6484) (r := -43/5) (H := 124508/17721 - 27/5)
    (vL := s + 27/5) (dL := -84577/6484 - -45/2) (vR := y + 27/5) (dR := x - (-43/5))
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
      intro u h1 h2
      rcases hmem _ (LB_mem h1 h2) with h | h | h
      · exact Or.inl (LB_left h (by norm_num) h1)
      · exact Or.inr (LB_right h (by simp only; linarith) h2)
      · exact (nosee (V := 44/5) (W := -43/5 - (-84577/6484)) (LB_right h (by norm_num) h2)
          (by linarith) (by linarith) (by norm_num) (by simp only; linarith) (by norm_num)).elim)
  -- 6. pocket T0: whatever R sees, M sees
  obtain ⟨-, -, T0⟩ := share (l := -37409/8564) (r := -14/5) (H := 58348/5731 - 47/5)
    (vL := 47/5 - s) (dL := -37409/8564 - -45/2) (vR := 47/5 - y) (dR := x - (-14/5))
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
      intro u h1 h2
      rcases hmem _ (T0_mem h1 h2) with h | h | h
      · exact Or.inl (T0_left h (by norm_num) h1)
      · exact Or.inr (T0_right h (by simp only; linarith) h2)
      · refine Or.inr ?_
        have h3 := T0_right h (by norm_num) h2
        simp only at h3
        have z0 : 0 ≤ -14/5 - u := by linarith
        have h4 : (47/5 - e) * (-14/5 - u) ≤ 413/20 * (-14/5 - u) :=
          mul_le_mul_of_nonneg_right (by linarith) z0
        have h5 : 32/5 * (-14/5 - u) ≤ (47/5 - y) * (-14/5 - u) :=
          mul_le_mul_of_nonneg_right (by linarith) z0
        have h6 : (58348/5731 - 47/5) * (x - (-14/5)) ≤ (58348/5731 - 47/5) * (6/5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        linarith)
  norm_num at T1 LB T0 RT RB
  obtain ⟨c1, c2, c3, c4⟩ := core s x y e hx1 hx2 (by linarith) hs2 (by linarith) hy2 (by linarith)
    (by linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
  rw [hGe, c1, c2, c3, c4]
  rfl

end AGP50
