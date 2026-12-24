module

public import AGP50.Region

/-!
# `P` is a simple rectilinear polygon with 50 true corners
-/

@[expose] public section

namespace AGP50

open ArtGallery Set

theorem check_inj : ∀ i ∈ List.range 50, ∀ j ∈ List.range 50, cq i = cq j → i = j := by
  decide +kernel

/-- The end points of edge `i`. -/
def ends (i : ℕ) : List (ℚ × ℚ) := [cq i, cq ((i + 1) % 50)]

/-- The degenerate box of one point. -/
def ptBox (v : ℚ × ℚ) : Box := ⟨v.1, v.1, v.2, v.2⟩

/-- Edges `i` and `j` are disjoint, or meet only in a common end point. -/
def PairOK (i j : ℕ) : Prop :=
  ((edgeBox i).inter (edgeBox j)).Empty ∨
    ∃ v ∈ ends i, ∃ w ∈ ends j, v = w ∧ ((edgeBox i).inter (edgeBox j)).Le (ptBox v)

instance (i j : ℕ) : Decidable (PairOK i j) := by unfold PairOK; infer_instance

theorem check_pairs : ∀ i ∈ List.range 50, ∀ j ∈ List.range 50, i ≠ j → PairOK i j := by
  decide +kernel

/-- Consecutive edges are not collinear: every corner is a true corner. -/
theorem check_true_corners : ∀ i ∈ List.range 50,
    ((cq ((i + 1) % 50)).1 - (cq i).1) * ((cq ((i + 2) % 50)).2 - (cq i).2)
      - ((cq ((i + 2) % 50)).1 - (cq i).1) * ((cq ((i + 1) % 50)).2 - (cq i).2) ≠ 0 := by
  decide +kernel

theorem ratPoint_injective : Function.Injective ratPoint := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [ratPoint, Prod.mk.injEq, Rat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem mem_ptBox {v : ℚ × ℚ} {p : Point} (h : (ptBox v).Mem p) : p = ratPoint v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Prod.ext (le_antisymm h2 h1) (le_antisymm h4 h3)

theorem left_mem (a b : Point) : a ∈ ArtGallery.segment a b :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

theorem right_mem (a b : Point) : b ∈ ArtGallery.segment a b :=
  ⟨1, zero_le_one, le_rfl, by simp⟩

theorem P_simple : P.Simple := by
  refine ⟨by rw [P_n]; norm_num, ?_, ?_⟩
  · intro i j hi hj h
    rw [P_n] at hi hj
    rw [P_vtx, P_vtx] at h
    exact check_inj i (List.mem_range.2 hi) j (List.mem_range.2 hj) (ratPoint_injective h)
  · intro i j hi hj hij
    apply Subset.antisymm
    · rintro p ⟨h1, h2⟩
      rw [P_n] at hi hj
      have m := inter_mem ((mem_edge hi).1 h1) ((mem_edge hj).1 h2)
      rcases check_pairs i (List.mem_range.2 hi) j (List.mem_range.2 hj) hij with h | ⟨v, v1, _, v2, rfl, h⟩
      · exact (h.not_mem m).elim
      · have hp := mem_ptBox (h.mem m)
        subst hp
        simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at v1 v2
        simp only [Polygon.commonEndpoints, P_n, P_vtx, mem_ofPred_eq]
        exact ⟨v1.imp (congrArg _) (congrArg _), v2.imp (congrArg _) (congrArg _)⟩
    · rintro p ⟨h1, h2⟩
      constructor
      · rcases h1 with rfl | rfl
        · exact left_mem _ _
        · exact right_mem _ _
      · rcases h2 with rfl | rfl
        · exact left_mem _ _
        · exact right_mem _ _

theorem P_orthogonal : P.Orthogonal := by
  intro i hi
  rw [P_n] at hi ⊢
  rw [P_vtx, P_vtx]
  rcases axis_parallel i (List.mem_range.2 hi) with h | h
  · exact Or.inl (by simp [ratPoint, h])
  · exact Or.inr (by simp [ratPoint, h])

theorem P_true_corners : TrueCorners P := by
  intro i hi
  rw [P_n] at hi ⊢
  have h := check_true_corners i (List.mem_range.2 hi)
  simp only [P_vtx, ratPoint]
  exact_mod_cast h

end AGP50
