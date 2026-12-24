# An orthogonal polygon whose only optimal guard set is irrational: formal proof in Lean 4

These files prove parts (a) and (b) of Theorem 1.1 of the paper [*An orthogonal polygon whose only optimal guard set is irrational*](../paper/main.pdf). They are about one polygon with 50 corners. All its corners are rational points, and all its edges are horizontal or vertical. A *guard set* is a finite set of points of the closed region such that every point of the region is joined to one of them by a segment inside the region.

That guards may have to stand at irrational points was shown by Abrahamsen, Adamaszek, and Miltzow [in 2017](https://doi.org/10.4230/LIPIcs.SoCG.2017.3), for polygons with slanted edges and three guards and for orthogonal polygons with nine; the method of pockets that two guards share is theirs. Meijer and Miltzow [showed it](https://doi.org/10.46298/dmtcs.11563) for slanted edges and two guards. Lean formalizations of the two results with slanted edges, by others, are named in `formalization.yaml`.

| name in `Challenge.lean` | what it says |
|---|---|
| `P_polygon` | The polygon is simple, its edges are horizontal or vertical, and its 50 corners are rational and true corners. |
| `P_covered` | The three points (−45/2, −2 + (4/5)√5), (17/4 − (11/4)√5, −19/4 + 3√5), (43/2, 11/4 − (3/5)√5) form a guard set. |
| `P_not_two` | **Theorem 1.1(a).** Every guard set has at least three guards. |
| `P_unique` | **Theorem 1.1(b).** There is no other guard set with at most three guards. |
| `P_no_rational` | None of the guards in it is a rational point. |

* **Not in Lean: part (c), that four guards at rational points are enough.** This is proved in the paper only. That three guards at rational points are not enough is in Lean.
* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones). `axioms.txt` shows the statements and their axioms as Lean prints them.
* **To read the statements** only `Challenge.lean` is needed (about 190 lines: the definitions, the 50 corners, the three guards, and the five theorems). The same definitions are in `AGP50/Spec.lean` and `AGP50/Defs.lean`, where the proof uses them.
* **The definitions of polygon, region, visibility, and guard set were not written for this proof.** They are copied word for word from Robert D. Barish's formalization of [the orthogonal art gallery problem](https://github.com/RBarish-UTokyo/OrthogonalArtGalleryProblem-ExistsR-Lean4), under its license, the Apache License 2.0 (`LICENSE-ArtGallery-Spec`). The list of corners, the three guards, and the definition of a true corner are ours.
* **Checked:** on 23 December 2026, these files were built from nothing on a Mac and on Linux, exit code 0 both times (Mathlib's compiled files were trusted). Lean's separate checker (`leanchecker`) replayed all 17 modules, exit code 0 both times. On Linux, `lake comparator` accepted all five theorems, with three kernels: con-ron, nanoda, and Lean's own. The output of the build on the Mac is in `build.log`.
  A separate session of Claude (Anthropic) that had not written the files compared the definitions with Barish's files and the statements with the paper, and compared the 50 corners with the rectangles in the paper by a program of its own; it did not run Lean. Another one, which did not run Lean either, compared `Challenge.lean` and `Solution.lean` with the files in `AGP50/` by a program: the definitions and the statements are the same text. Claude wrote these files under the author's direction. No human expert has read the formal proof yet.

## The files, in an order for reading

| file | paper | content |
|---|---|---|
| `Challenge.lean` | Theorem 1.1(a), (b) | the statements, with a deliberate `sorry` in place of each proof |
| `Solution.lean` | | the same statements, proved from `AGP50/Main.lean` |
| `comparator.json` | | tells `lake comparator` to check that the statements agree and which axioms are allowed |
| `formalization.yaml` | | sources, earlier work, how the proof was made, its limits, the state of review |
| `AGP50/Spec` | Section 1 | polygon, region, visibility, guard set; copied, see above |
| `AGP50/Defs` | Theorem 1.1, Section 2 | the 50 corners, the three guards, what a true corner is |
| `AGP50/RegionDefs`, `Region`, `RegionEq` | Section 2 | the region of the polygon is the union of 15 rectangles (`filled_eq`) |
| `AGP50/SimplePoly` | Section 2 | the polygon is simple and orthogonal, and its corners are true corners |
| `AGP50/Mouth` | Lemma 3.1(a) | what a guard must satisfy to see a point of a pocket (`mouth`) |
| `AGP50/Witness` | Lemma 5.1 (only for the six corners that are needed), Proposition 5.2 | at least three guards (`three_le_card`), and where three guards must stand (`guard_places`) |
| `AGP50/Identities`, `Core` | Section 7 | the five inequalities have only one solution (`core`), and it is irrational |
| `AGP50/Unique` | Lemma 3.1(b), Proposition 6.1 | the five inequalities; there is only one guard set with at most three guards (`cover_unique`) |
| `AGP50/CoverCheck`, `CoverStrips`, `CoverData` | instead of Section 4 | the three guards see everything: a test in exact arithmetic for triangles and trapezoids, a proof that the test is right, and the list of 33 of them |
| `AGP50/Main` | Theorem 1.1(a), (b) | the five theorems, and one that sums them up |
| `AGP50/Axioms` | | prints the statements and their axioms during the build |

The Lean files name the pockets differently: `T1`, `T0`, `LB`, `RT`, `RB` are K₁, K₂, K₃, K₄, K₅ in the paper.

## Build

Lean `v4.37.1` and Mathlib `v4.37.1`. Install [elan](https://github.com/leanprover/elan) and run this inside this folder:

```
lake exe cache get
lake build
```

This takes about a minute on a recent laptop, after the download. The only warnings to expect are the five about `sorry` in `Challenge.lean`. The build prints the theorems and the axioms that they use; the expected output is in `axioms.txt`.

To replay the proof with Lean's separate checker: `lake env leanchecker Solution`, and the same for the other modules. To compare statements and proofs: `lake comparator` (Linux, with `bubblewrap`). All files use Lean's module system.

## What is not in Lean

* **Part (c) of Theorem 1.1:** that the four rational points (−45/2, −1/5), (−2, 2), (−9/5, 2), (43/2, 7/5) form a guard set.
* **Every sentence of the paper.** The formal proof uses the same five inequalities as the paper and derives them in the same way. But it does not use Lemma 7.1: in its place it uses three instances of the inequality behind the lemma, with explicit numbers. And it does not use the argument of Section 4: in its place it checks a list of triangles and trapezoids. So Lemma 3.1(c), which the paper uses only there, is not in Lean. Some rough bounds in Sections 5 and 6 have other numbers in Lean.
* **That the 50 listed corners are the corners of the polygon in Section 2 of the paper,** which is described there as a union of 13 rectangles. Programs have compared the two. The theorems in Lean are about the list.
* **The remarks in Section 8 of the paper.** In particular, nothing is said here about the smallest number of corners of such a polygon.
