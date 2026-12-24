module

public import AGP50.Defs

/-!
# The closed region as a union of 15 rectangles

`Region` is a concrete description of the closed region of `P`.  `AGP50.filled_eq` (file
`RegionEq.lean`) proves that it is the region `P.filled` of the independent specification.
-/

@[expose] public section

namespace AGP50

open ArtGallery

/-- A closed axis-parallel rectangle `[x0, x1] × [lo, hi]` with rational sides. -/
structure Box where
  x0 : ℚ
  x1 : ℚ
  lo : ℚ
  hi : ℚ

/-- The point `p` lies in the closed rectangle `b`. -/
def Box.Mem (b : Box) (p : Point) : Prop :=
  (b.x0 : ℝ) ≤ p.1 ∧ p.1 ≤ (b.x1 : ℝ) ∧ (b.lo : ℝ) ≤ p.2 ∧ p.2 ≤ (b.hi : ℝ)

/-- 15 closed rectangles whose union is the closed region of `P`. -/
def rects : List Box :=
  [⟨-49/2, -9/2, -27/5, 23/2⟩,
   ⟨-113/5, -45/2, -27/5, 27/2⟩,
   ⟨-45/2, -112/5, -37/5, 23/2⟩,
   ⟨-6097721/280400, -52/5, -27/5, 3130918/133925⟩,
   ⟨-84577/6484, -52/5, -124508/17721, 3130918/133925⟩,
   ⟨-84577/6484, -43/5, -124508/17721, 23/2⟩,
   ⟨-27/4, -9/2, -37/4, 23/2⟩,
   ⟨-27/4, 13/10, -37/4, 47/5⟩,
   ⟨-27/4, 93/4, -37/4, 29/4⟩,
   ⟨-37409/8564, -14/5, -37/4, 58348/5731⟩,
   ⟨-11/5, -8/5, -37/4, 57/5⟩,
   ⟨7/4, 1195/88, -37/4, 391/30⟩,
   ⟨8, 118/11, -1069/100, 391/30⟩,
   ⟨107/5, 43/2, -45/4, 29/4⟩,
   ⟨43/2, 108/5, -37/4, 37/4⟩]

/-- The closed region of `P`, as the union of the rectangles. -/
def Region : Set Point := {p | ∃ b ∈ rects, b.Mem p}

/-- The 22 vertical slabs between consecutive corner abscissas: `P` is `x`-monotone, and over
`[x0, x1]` it is `lo ≤ y ≤ hi`. -/
def slabs : List Box :=
  [⟨-49/2, -113/5, -27/5, 23/2⟩,
   ⟨-113/5, -45/2, -27/5, 27/2⟩,
   ⟨-45/2, -112/5, -37/5, 23/2⟩,
   ⟨-112/5, -6097721/280400, -27/5, 23/2⟩,
   ⟨-6097721/280400, -84577/6484, -27/5, 3130918/133925⟩,
   ⟨-84577/6484, -52/5, -124508/17721, 3130918/133925⟩,
   ⟨-52/5, -43/5, -124508/17721, 23/2⟩,
   ⟨-43/5, -27/4, -27/5, 23/2⟩,
   ⟨-27/4, -9/2, -37/4, 23/2⟩,
   ⟨-9/2, -37409/8564, -37/4, 47/5⟩,
   ⟨-37409/8564, -14/5, -37/4, 58348/5731⟩,
   ⟨-14/5, -11/5, -37/4, 47/5⟩,
   ⟨-11/5, -8/5, -37/4, 57/5⟩,
   ⟨-8/5, 13/10, -37/4, 47/5⟩,
   ⟨13/10, 7/4, -37/4, 29/4⟩,
   ⟨7/4, 8, -37/4, 391/30⟩,
   ⟨8, 118/11, -1069/100, 391/30⟩,
   ⟨118/11, 1195/88, -37/4, 391/30⟩,
   ⟨1195/88, 107/5, -37/4, 29/4⟩,
   ⟨107/5, 43/2, -45/4, 29/4⟩,
   ⟨43/2, 108/5, -37/4, 37/4⟩,
   ⟨108/5, 93/4, -37/4, 29/4⟩]

end AGP50
