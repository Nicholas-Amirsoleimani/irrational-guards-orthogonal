module

public import AGP50.Region

/-!
# `P.filled = Region`

The complement of the interior of the region is covered by finitely many closed pieces (above and
below each slab, left and right of everything).  They meet the region only in the boundary, so a
component of the complement of the boundary lies on one side; inside it is bounded, outside it
contains a vertical ray.
-/

@[expose] public section

namespace AGP50

open ArtGallery Set

theorem Region_bound {p : Point} (h : p ∈ Region) :
    -49/2 ≤ p.1 ∧ p.1 ≤ 93/4 ∧ -45/4 ≤ p.2 ∧ p.2 ≤ 3130918/133925 := by
  obtain ⟨r, hr, hp⟩ := h
  have := (check_bound r hr).mem hp
  unfold Box.Mem at this
  push_cast at this
  exact this

theorem mem_edge_boundary {i : ℕ} (hi : i ∈ List.range 50) {p : Point} (h : (edgeBox i).Mem p) :
    p ∈ P.boundary :=
  ⟨i, by rw [P_n]; exact List.mem_range.1 hi, (mem_edge (List.mem_range.1 hi)).2 h⟩

theorem boundary_subset : P.boundary ⊆ Region := by
  rintro p ⟨i, hi, hp⟩
  rw [P_n] at hi
  obtain ⟨r, hr, hle⟩ := check_edges i (List.mem_range.2 hi)
  exact ⟨r, hr, hle.mem ((mem_edge hi).1 hp)⟩

theorem slab_subset {s : Box} (hs : s ∈ slabs) {p : Point} (hp : s.Mem p) : p ∈ Region := by
  obtain ⟨r, hr, hle⟩ := check_slabs s hs
  exact ⟨r, hr, hle.mem hp⟩

/-- The closed set outside: left, right, above and below. -/
def Outer : Set Point :=
  {p | p.1 ≤ -49/2} ∪ {p | 93/4 ≤ p.1} ∪
    ⋃ s ∈ slabs, {p : Point | (s.x0 : ℝ) ≤ p.1 ∧ p.1 ≤ s.x1 ∧ ((s.hi : ℝ) ≤ p.2 ∨ p.2 ≤ s.lo)}

theorem isClosed_box (b : Box) : IsClosed {p : Point | b.Mem p} := by
  unfold Box.Mem
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))
  · exact isClosed_le continuous_const continuous_fst
  · exact isClosed_le continuous_fst continuous_const
  · exact isClosed_le continuous_const continuous_snd
  · exact isClosed_le continuous_snd continuous_const

theorem isClosed_Region : IsClosed Region := by
  have : Region = ⋃ b ∈ {b | b ∈ rects}, {p : Point | b.Mem p} := by
    ext p; simp [Region]
  rw [this]
  exact (List.finite_toSet rects).isClosed_biUnion fun b _ => isClosed_box b

theorem isClosed_Outer : IsClosed Outer := by
  refine IsClosed.union (IsClosed.union ?_ ?_) ?_
  · exact isClosed_le continuous_fst continuous_const
  · exact isClosed_le continuous_const continuous_fst
  · have h := (List.finite_toSet slabs).isClosed_biUnion
      (f := fun s : Box => {p : Point | (s.x0 : ℝ) ≤ p.1 ∧ p.1 ≤ s.x1 ∧ ((s.hi : ℝ) ≤ p.2 ∨ p.2 ≤ s.lo)}) ?_
    · exact h
    · intro s _
      refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.union (s₁ := {p : Point | (s.hi : ℝ) ≤ p.2}) (s₂ := {p : Point | p.2 ≤ s.lo}) ?_ ?_))
      · exact isClosed_le continuous_const continuous_fst
      · exact isClosed_le continuous_fst continuous_const
      · exact isClosed_le continuous_const continuous_snd
      · exact isClosed_le continuous_snd continuous_const

theorem Region_union_Outer (p : Point) : p ∈ Region ∪ Outer := by
  by_cases h1 : p.1 ≤ -49/2
  · exact Or.inr (Or.inl (Or.inl h1))
  by_cases h2 : 93/4 ≤ p.1
  · exact Or.inr (Or.inl (Or.inr h2))
  push Not at h1 h2
  obtain ⟨s, hs, h3, h4⟩ := exists_slab slabs (-49/2) (93/4) p.1 check_chain
    (by push_cast; exact h1) (by push_cast; exact h2.le)
  by_cases h5 : (s.hi : ℝ) ≤ p.2 ∨ p.2 ≤ s.lo
  · refine Or.inr (Or.inr ?_)
    simp only [mem_iUnion]
    exact ⟨s, hs, h3, h4, h5⟩
  · push Not at h5
    exact Or.inl (slab_subset hs ⟨h3, h4, h5.2.le, h5.1.le⟩)

theorem boundary_of_check {r b : Box} (h : (r.inter b).Empty ∨
    ∃ i ∈ List.range 50, (r.inter b).Le (edgeBox i)) {p : Point} (hr : r.Mem p) (hb : b.Mem p) :
    p ∈ P.boundary := by
  rcases h with h | ⟨i, hi, h⟩
  · exact (h.not_mem (inter_mem hr hb)).elim
  · exact mem_edge_boundary hi (h.mem (inter_mem hr hb))

theorem Region_inter_Outer {p : Point} (h1 : p ∈ Region) (h2 : p ∈ Outer) : p ∈ P.boundary := by
  obtain ⟨b1, b2, b3, b4⟩ := Region_bound h1
  obtain ⟨r, hr, hp⟩ := h1
  rcases h2 with (h2 | h2) | h2
  · have h2' : p.1 ≤ -49/2 := h2
    refine boundary_of_check (check_left r hr) hp ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · have h2' : 93/4 ≤ p.1 := h2
    refine boundary_of_check (check_right r hr) hp ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · simp only [mem_iUnion] at h2
    obtain ⟨s, hs, h3, h4, h5 | h5⟩ := h2
    · refine boundary_of_check (check_top r hr s hs) hp ⟨h3, h4, h5, ?_⟩
      push_cast; linarith
    · refine boundary_of_check (check_bot r hr s hs) hp ⟨h3, h4, ?_, h5⟩
      push_cast; linarith

/-- The region is star-shaped along vertical lines with respect to height `0`. -/
theorem Region_vertical {x y z : ℝ} (h : ((x, y) : Point) ∈ Region)
    (hz : (0 ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ 0)) : ((x, z) : Point) ∈ Region := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h
  obtain ⟨z1, z2⟩ := check_zero r hr
  have z1' : (r.lo : ℝ) ≤ 0 := by exact_mod_cast z1
  have z2' : (0 : ℝ) ≤ r.hi := by exact_mod_cast z2
  simp only at h1 h2 h3 h4
  refine ⟨r, hr, h1, h2, ?_, ?_⟩ <;> simp only <;> rcases hz with hz | hz <;> linarith

theorem ray_unbounded {p : Point} (T : Set ℝ) (hT : IsPreconnected T) (hp : p.2 ∈ T)
    (hun : ∀ R : ℝ, ∃ t ∈ T, R < |t|) (hout : ∀ t ∈ T, ((p.1, t) : Point) ∉ P.boundary) :
    ¬ IsBoundedSet (connectedComponentIn P.boundaryᶜ p) := by
  rintro ⟨R, hR⟩
  have hc : IsPreconnected ((fun t : ℝ => ((p.1, t) : Point)) '' T) :=
    hT.image _ (Continuous.prodMk continuous_const continuous_id).continuousOn
  have hsub : ((fun t : ℝ => ((p.1, t) : Point)) '' T) ⊆ connectedComponentIn P.boundaryᶜ p := by
    refine hc.subset_connectedComponentIn ⟨p.2, hp, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hout t ht
  obtain ⟨t, ht, h⟩ := hun R
  exact absurd (hR _ (hsub ⟨t, ht, rfl⟩)).2 (not_le.2 h)

/-- **The specification's region is the union of the 15 rectangles.** -/
theorem filled_eq : P.filled = Region := by
  apply Subset.antisymm
  · rintro p (hp | hp)
    · exact boundary_subset hp
    · by_contra hn
      revert hp
      show ¬ IsBoundedSet (connectedComponentIn P.boundaryᶜ p)
      rcases le_total 0 p.2 with h0 | h0
      · refine ray_unbounded (Ici p.2) isPreconnected_Ici self_mem_Ici ?_ ?_
        · intro R
          refine ⟨max p.2 (R + 1), mem_Ici.2 (le_max_left _ _), ?_⟩
          have := le_max_right p.2 (R + 1)
          exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        · intro t ht hb
          exact hn (Region_vertical (boundary_subset hb) (Or.inl ⟨h0, ht⟩))
      · refine ray_unbounded (Iic p.2) isPreconnected_Iic self_mem_Iic ?_ ?_
        · intro R
          refine ⟨min p.2 (-(R + 1)), mem_Iic.2 (min_le_left _ _), ?_⟩
          have := min_le_right p.2 (-(R + 1))
          exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
        · intro t ht hb
          exact hn (Region_vertical (boundary_subset hb) (Or.inr ⟨ht, h0⟩))
  · intro p hp
    by_cases hb : p ∈ P.boundary
    · exact Or.inl hb
    refine Or.inr ?_
    have hpc : p ∈ P.boundaryᶜ := hb
    have hsub : connectedComponentIn P.boundaryᶜ p ⊆ Region := by
      intro q hq
      by_contra hqR
      have hqO : q ∈ Outer := (Region_union_Outer q).resolve_left hqR
      obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1
        (isPreconnected_connectedComponentIn (x := p) (F := P.boundaryᶜ)) Region Outer
        isClosed_Region isClosed_Outer (fun z _ => Region_union_Outer z)
        ⟨p, mem_connectedComponentIn hpc, hp⟩ ⟨q, hq, hqO⟩
      exact connectedComponentIn_subset _ _ hz (Region_inter_Outer hz1 hz2)
    refine ⟨25, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := Region_bound (hsub hq)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end AGP50
