module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Polygon, visibility and guard definitions (independent specification)

Every definition in the namespace `ArtGallery` below is copied, word for word, from

* `ArtGallery/Spec.lean` (section "Polygons") and
* `ArtGallery/Orthogonal/Spec.lean` (`Polygon.Orthogonal`)

of the repository `https://github.com/RBarish-UTokyo/OrthogonalArtGalleryProblem-ExistsR-Lean4`
(the first file is identical in `https://github.com/RBarish-UTokyo/ArtGalleryProblem-ExistsR-Lean4`),
licensed under the Apache License 2.0; the license text is in `LICENSE-ArtGallery-Spec` at the top
of this project.  Changes: the parts not needed here (complexity classes, ETR, boundary guarding,
encodings) are left out.  Nothing was altered in the definitions that are kept.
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

/-- The polygon has a guard set of cardinality `k`. -/
def HasGuardSetOfCard (k : ℕ) : Prop :=
  ∃ G : Finset Point, G.card = k ∧ P.IsGuardSet (G : Set Point)

/-- `G` is an optimal guard set: a guard set of minimum cardinality. -/
def IsOptimalGuardSet (G : Finset Point) : Prop :=
  P.IsGuardSet (G : Set Point) ∧
    ∀ G' : Finset Point, P.IsGuardSet (G' : Set Point) → G.card ≤ G'.card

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
