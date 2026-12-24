module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt

/-!
# An orthogonal polygon whose only optimal guard set is irrational: the statements

*There is a simple polygon with 50 rational corners and only horizontal and vertical edges for which
every guard set has at least three guards, and exactly one guard set has three.  In it, no guard has
two rational coordinates.*

This file contains everything that is needed to read the theorems: the definitions of polygon,
region, visibility and guard set, the 50 corners, the three guards, and five theorems about them.
The `sorry`s at the end are deliberate; the theorems are proved in `Solution.lean`.

*The definitions in the namespace `ArtGallery`* are not ours.  They are copied, word for word, from

* `ArtGallery/Spec.lean` (section "Polygons") and
* `ArtGallery/Orthogonal/Spec.lean` (`Polygon.Orthogonal`)

of Robert D. Barish's repository
`https://github.com/RBarish-UTokyo/OrthogonalArtGalleryProblem-ExistsR-Lean4`, licensed under the
Apache License 2.0; the license text is in `LICENSE-ArtGallery-Spec` in this folder.  Changes: the
parts not needed here are left out.  Nothing was altered in the definitions that are kept.  The proof
uses the same definitions from `AGP50/Spec.lean`.

*The definitions in the namespace `AGP50`* (the corners, the polygon, the three guards, and what a
true corner is) are those of `AGP50/Defs.lean`.

*How to read them.*  A polygon is given by the list of its corners in boundary order.  Its region
(`filled`) is the boundary together with all points that the boundary encloses.  Two points see each
other if the segment between them lies in the region; it may touch the boundary.  A guard set is a set
of points of the region such that every point of the region is seen by one of them; guards may stand
anywhere in the region, also on the boundary.

*Not stated here:* that four guards at rational points are enough.  This is proved in the paper only.
-/

@[expose] public section

namespace ArtGallery

/-- A point of the plane. -/
abbrev Point : Type := ℝ × ℝ

/-- The closed segment from `a` to `b`. -/
def segment (a b : Point) : Set Point :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))}

/-- A set of points is bounded when it lies in some square centred at the origin. -/
def IsBoundedSet (S : Set Point) : Prop :=
  ∃ R : ℝ, ∀ p ∈ S, |p.1| ≤ R ∧ |p.2| ≤ R

/-- A polygon: its vertices in boundary order. -/
structure Polygon where
  /-- The vertex list `v₀, v₁, …, vₙ₋₁`; edge `i` joins `vᵢ` to `v_{(i+1) mod n}`. -/
  vertices : List Point

namespace Polygon

variable (P : Polygon)

/-- The number of vertices `n`. -/
def n : ℕ := P.vertices.length

/-- Total vertex lookup: `vtx i` is the `i`-th vertex, or the origin if `i ≥ n`. -/
def vtx (i : ℕ) : Point := P.vertices.getD i (0, 0)

/-- Edge `i` is the closed segment from vertex `i` to vertex `(i+1) mod n`. -/
def edge (i : ℕ) : Set Point := segment (P.vtx i) (P.vtx ((i + 1) % P.n))

/-- The boundary: the union of all edges. -/
def boundary : Set Point := {p | ∃ i, i < P.n ∧ p ∈ P.edge i}

/-- The vertex points shared by edges `i` and `j`. -/
def commonEndpoints (i j : ℕ) : Set Point :=
  {p | (p = P.vtx i ∨ p = P.vtx ((i + 1) % P.n)) ∧ (p = P.vtx j ∨ p = P.vtx ((j + 1) % P.n))}

/-- The standard notion of a simple polygon: at least three vertices, pairwise
distinct, and any two distinct edges intersect exactly in their common
endpoints.  No general-position assumption is made. -/
def Simple : Prop :=
  3 ≤ P.n ∧
  (∀ i j, i < P.n → j < P.n → P.vtx i = P.vtx j → i = j) ∧
  (∀ i j, i < P.n → j < P.n → i ≠ j → P.edge i ∩ P.edge j = P.commonEndpoints i j)

/-- The closed region of the polygon: the boundary together with every point whose
connected component in the complement of the boundary is bounded. -/
def filled : Set Point :=
  P.boundary ∪ {p | IsBoundedSet (connectedComponentIn P.boundaryᶜ p)}

/-- `p` and `q` see each other: the closed segment `pq` lies in the closed region. -/
def Sees (p q : Point) : Prop := segment p q ⊆ P.filled

/-- `G` is a guard set: its points lie in the region, and every point of the region is seen by
some point of `G`. -/
def IsGuardSet (G : Set Point) : Prop :=
  G ⊆ P.filled ∧ ∀ p ∈ P.filled, ∃ g ∈ G, P.Sees g p

/-- The polygon is *orthogonal* (rectilinear): every edge is horizontal or vertical, i.e. the two
endpoints of every edge have the same first or the same second coordinate. -/
def Orthogonal : Prop :=
  ∀ i, i < P.n → (P.vtx i).1 = (P.vtx ((i + 1) % P.n)).1 ∨
    (P.vtx i).2 = (P.vtx ((i + 1) % P.n)).2

end Polygon

/-- The point with rational coordinates `p`. -/
def ratPoint (p : ℚ × ℚ) : Point := ((p.1 : ℝ), (p.2 : ℝ))

/-- A point with rational coordinates. -/
def IsRationalPoint (p : Point) : Prop := ∃ a b : ℚ, p = ((a : ℝ), (b : ℝ))

end ArtGallery

namespace AGP50

open ArtGallery

/-- The 50 corners in boundary order, all rational. -/
def corners : List (ℚ × ℚ) :=
  [(-49/2, -27/5), (-45/2, -27/5), (-45/2, -37/5),
   (-112/5, -37/5), (-112/5, -27/5), (-84577/6484, -27/5),
   (-84577/6484, -124508/17721), (-43/5, -124508/17721), (-43/5, -27/5),
   (-27/4, -27/5), (-27/4, -37/4), (8, -37/4),
   (8, -1069/100), (118/11, -1069/100), (118/11, -37/4),
   (107/5, -37/4), (107/5, -45/4), (43/2, -45/4),
   (43/2, -37/4), (93/4, -37/4), (93/4, 29/4),
   (108/5, 29/4), (108/5, 37/4), (43/2, 37/4),
   (43/2, 29/4), (1195/88, 29/4), (1195/88, 391/30),
   (7/4, 391/30), (7/4, 29/4), (13/10, 29/4),
   (13/10, 47/5), (-8/5, 47/5), (-8/5, 57/5),
   (-11/5, 57/5), (-11/5, 47/5), (-14/5, 47/5),
   (-14/5, 58348/5731), (-37409/8564, 58348/5731), (-37409/8564, 47/5),
   (-9/2, 47/5), (-9/2, 23/2), (-52/5, 23/2),
   (-52/5, 3130918/133925), (-6097721/280400, 3130918/133925), (-6097721/280400, 23/2),
   (-45/2, 23/2), (-45/2, 27/2), (-113/5, 27/2),
   (-113/5, 23/2), (-49/2, 23/2)]

/-- The polygon `P` (in the sense of `ArtGallery.Polygon`) with these corners. -/
def P : Polygon := ⟨corners.map ratPoint⟩

/-- Every corner is a true corner: no corner lies on the line through its two neighbors. -/
def TrueCorners (Q : Polygon) : Prop :=
  ∀ i, i < Q.n →
    ((Q.vtx ((i + 1) % Q.n)).1 - (Q.vtx i).1) * ((Q.vtx ((i + 2) % Q.n)).2 - (Q.vtx i).2)
      - ((Q.vtx ((i + 2) % Q.n)).1 - (Q.vtx i).1) * ((Q.vtx ((i + 1) % Q.n)).2 - (Q.vtx i).2) ≠ 0

/-- The left guard `(-45/2, -2 + (4/5)√5)`. -/
noncomputable def guardL : Point := (-45/2, -2 + 4/5 * √5)

/-- The middle guard `(17/4 - (11/4)√5, -19/4 + 3√5)`. -/
noncomputable def guardM : Point := (17/4 - 11/4 * √5, -19/4 + 3 * √5)

/-- The right guard `(43/2, 11/4 - (3/5)√5)`. -/
noncomputable def guardR : Point := (43/2, 11/4 - 3/5 * √5)

end AGP50

/-! ## The theorems -/

open ArtGallery AGP50

/-- **The polygon.**  `P` is simple, every edge is horizontal or vertical, it has 50 corners, each of
them is a true corner, and all corners are rational points. -/
theorem P_polygon : P.Simple ∧ P.Orthogonal ∧ P.n = 50 ∧ TrueCorners P ∧
    (∀ v ∈ P.vertices, IsRationalPoint v) := by
  sorry

/-- **Three guards are enough.**  The points `guardL`, `guardM` and `guardR` form a guard set of
`P`. -/
theorem P_covered : P.IsGuardSet (({guardL, guardM, guardR} : Finset Point) : Set Point) := by
  sorry

/-- **Two guards are not enough.**  Every guard set of `P` has at least three guards.  (Theorem 1.1(a)
of the paper.) -/
theorem P_not_two (G : Finset Point) (h : P.IsGuardSet (G : Set Point)) : 3 ≤ G.card := by
  sorry

/-- **Uniqueness.**  A finite set of at most three points is a guard set of `P` if and only if it
consists of the three points `guardL`, `guardM` and `guardR`.  (Theorem 1.1(b) of the paper.) -/
theorem P_unique (G : Finset Point) :
    (P.IsGuardSet (G : Set Point) ∧ G.card ≤ 3) ↔ G = {guardL, guardM, guardR} := by
  sorry

/-- **No rational guard.**  In a guard set of `P` with at most three guards, no guard has two rational
coordinates. -/
theorem P_no_rational (G : Finset Point) (h : P.IsGuardSet (G : Set Point)) (hc : G.card ≤ 3) :
    ∀ g ∈ G, ¬ IsRationalPoint g := by
  sorry
