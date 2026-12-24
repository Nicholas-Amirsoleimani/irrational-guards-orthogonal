module

public import AGP50.Spec
public import Mathlib.Analysis.Real.Sqrt

/-!
# The polygon with 50 corners

Only definitions: the corner list (rational numbers, in boundary order), the three guards, and what
it means that every corner is a true corner.
-/

@[expose] public section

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
