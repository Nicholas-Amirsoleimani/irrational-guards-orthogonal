# An orthogonal polygon whose only optimal guard set is irrational

The art gallery problem asks how few guards can see a whole room. Do the guards ever have to stand at positions that no fraction can describe?

In general, yes. Abrahamsen, Adamaszek, and Miltzow [showed in 2017](https://doi.org/10.4230/LIPIcs.SoCG.2017.3) that three guards can be forced to irrational positions if the room may have slanted walls; Meijer and Miltzow [showed in 2026](https://doi.org/10.46298/dmtcs.11563) that two can be. For rooms in which all walls are horizontal or vertical, the example in the 2017 paper has nine guards. The paper in this repository gives such a room with three:

- It has 50 corners, all with rational coordinates, and no pillars.
- Two guards cannot see all of it. Three can, but only in one way, and then their coordinates contain √5: (−45/2, −2 + (4/5)√5), (17/4 − (11/4)√5, −19/4 + 3√5), (43/2, 11/4 − (3/5)√5).
- If the guards have to stand at rational points, four are needed, and four are enough.

I am not aware of an earlier example with horizontal and vertical walls and fewer than nine guards.

The proof in the paper is short and can be checked by hand. The first two points are also verified in the proof assistant Lean 4. The third one is not: that four rational positions are enough is proved in the paper only. (That three are not enough is verified.)

> **Preprint, 23 December 2026.** The paper has not been peer reviewed. Claude (Anthropic) was used throughout the work; see the note at the end of the paper. If you find an error, please open an issue.

| Folder | Content |
|---|---|
| [`paper/`](paper/main.pdf) | The paper (11 pages) with its LaTeX source |
| `programs/` | Programs that check the numbers and draw the figures |
| `lean/` | The formal proof in Lean 4 with Mathlib |

## The formal proof

To see what is verified, it is enough to read one file, [`lean/Challenge.lean`](lean/Challenge.lean), about 190 lines: the definitions and the five theorems, with nothing but Mathlib behind them. `lean/Solution.lean` contains the same theorems with their proofs, which come from the folder `lean/AGP50/`. Lean's `lake comparator` checks that the statements in the two files agree. [`lean/README.md`](lean/README.md) says what is not in Lean, and [`lean/formalization.yaml`](lean/formalization.yaml) describes the sources and what has been checked.

| Theorem | What it says |
|---|---|
| `P_polygon` | The polygon is simple, its edges are horizontal or vertical, and its 50 vertices are rational and true corners |
| `P_covered` | The three points form a guard set |
| `P_not_two` | Every guard set has at least three guards |
| `P_unique` | There is no other guard set with at most three guards |
| `P_no_rational` | None of the guards in it is a rational point |

The definitions of polygon, region, visibility, and guard set (in `Challenge.lean`, and in `lean/AGP50/Spec.lean` for the proofs) were not written for this proof. They are copied word for word from Robert D. Barish's formalization of [the orthogonal art gallery problem](https://github.com/RBarish-UTokyo/OrthogonalArtGalleryProblem-ExistsR-Lean4), under its license, the Apache License 2.0 (`lean/LICENSE-ArtGallery-Spec`).

To check the proof, install [elan](https://github.com/leanprover/elan) and run this inside `lean/`:

```
lake exe cache get
lake build
```

The build prints the theorems and the axioms they use, which are the standard ones: `propext`, `Classical.choice`, and `Quot.sound`. The expected output is in `lean/axioms.txt`.

The Lean files name the pockets differently: `T1`, `T0`, `LB`, `RT`, `RB` are K₁, K₂, K₃, K₄, K₅ in the paper.

## The programs

They need only Python 3.9 or later and work with exact numbers (only the figures are drawn with rounded ones). The paper does not depend on them.

```
python3 programs/check_paper.py          # the numbers and inequalities in the paper; reads the coordinates and tables from paper/main.tex (a few seconds)
python3 programs/check_cover.py          # a second proof that the three guards see everything (a few seconds)
python3 programs/check_cover.py --nudge  # moves the guards by 10^-9, one at a time; then something is unseen (half a minute)
python3 programs/figures.py              # rewrites the two figures in paper/figs/
```

To build the paper: `tectonic paper/main.tex`, or `pdflatex`, `bibtex`, then `pdflatex` twice, inside `paper/`.

## License

The paper (text and figures in `paper/`) is under [CC BY 4.0](LICENSE-paper). The programs and the formal proof (`programs/`, `lean/`) are under the [Apache License 2.0](LICENSE).
