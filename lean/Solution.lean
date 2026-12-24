module

public import AGP50.Main

/-!
# The proved statements

`Challenge.lean` states the five theorems with nothing but Mathlib and the definitions they need.  Here
the same statements are derived from the proofs in the folder `AGP50`.  There the theorems have the same
names in the namespace `AGP50`; the compared theorems, here and in `Challenge.lean`, stand outside of
every namespace.
-/

@[expose] public section

open ArtGallery AGP50

/-- **The polygon**: simple, horizontal and vertical edges, 50 corners, true corners, rational points;
proved in `AGP50/Main.lean` as `AGP50.P_polygon`. -/
theorem P_polygon : P.Simple ∧ P.Orthogonal ∧ P.n = 50 ∧ TrueCorners P ∧
    (∀ v ∈ P.vertices, IsRationalPoint v) :=
  AGP50.P_polygon

/-- **Three guards are enough**; proved in `AGP50/Main.lean` as `AGP50.P_covered`. -/
theorem P_covered : P.IsGuardSet (({guardL, guardM, guardR} : Finset Point) : Set Point) :=
  AGP50.P_covered

/-- **Two guards are not enough**; proved in `AGP50/Main.lean` as `AGP50.P_not_two`. -/
theorem P_not_two (G : Finset Point) (h : P.IsGuardSet (G : Set Point)) : 3 ≤ G.card :=
  AGP50.P_not_two G h

/-- **Uniqueness**; proved in `AGP50/Main.lean` as `AGP50.P_unique`. -/
theorem P_unique (G : Finset Point) :
    (P.IsGuardSet (G : Set Point) ∧ G.card ≤ 3) ↔ G = {guardL, guardM, guardR} :=
  AGP50.P_unique G

/-- **No rational guard**; proved in `AGP50/Main.lean` as `AGP50.P_no_rational`. -/
theorem P_no_rational (G : Finset Point) (h : P.IsGuardSet (G : Set Point)) (hc : G.card ≤ 3) :
    ∀ g ∈ G, ¬ IsRationalPoint g :=
  AGP50.P_no_rational G h hc
