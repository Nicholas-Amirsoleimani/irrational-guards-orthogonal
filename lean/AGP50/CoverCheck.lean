module

public import AGP50.RegionEq
public import AGP50.Core

/-!
# A verified checker for the cover

Numbers `a + b√5` with rational `a, b` are pairs `Q5`.  The checker `slabCheck` looks at one slab of
the region, cut into strips and cells, and tests with exact rational arithmetic that the guard named
for a cell sees the four corners of that cell past every step of the region on the way.  Its
correctness is proved here; the data are in `CoverData.lean`.
-/

@[expose] public section

namespace AGP50

open ArtGallery Set

/-- The number `a + b√5`. -/
structure Q5 where
  a : ℚ
  b : ℚ

namespace Q5

/-- The real number a pair stands for. -/
noncomputable def val (z : Q5) : ℝ := z.a + z.b * √5

def ofQ (q : ℚ) : Q5 := ⟨q, 0⟩
def sub (z w : Q5) : Q5 := ⟨z.a - w.a, z.b - w.b⟩
def add (z w : Q5) : Q5 := ⟨z.a + w.a, z.b + w.b⟩
def mul (z w : Q5) : Q5 := ⟨z.a * w.a + 5 * (z.b * w.b), z.a * w.b + z.b * w.a⟩
def neg (z : Q5) : Q5 := ⟨-z.a, -z.b⟩

@[simp] theorem val_ofQ (q : ℚ) : (ofQ q).val = q := by simp [val, ofQ]
@[simp] theorem val_sub (z w : Q5) : (z.sub w).val = z.val - w.val := by
  simp only [val, sub]; push_cast; ring
@[simp] theorem val_add (z w : Q5) : (z.add w).val = z.val + w.val := by
  simp only [val, add]; push_cast; ring
@[simp] theorem val_neg (z : Q5) : z.neg.val = -z.val := by
  simp only [val, neg]; push_cast; ring
@[simp] theorem val_mul (z w : Q5) : (z.mul w).val = z.val * w.val := by
  simp only [val, mul]; push_cast
  linear_combination (-(z.b : ℝ) * w.b) * sqrt5_sq

/-- Test for `0 < a + b√5`. -/
def ps (z : Q5) : Bool :=
  (decide (0 < z.a) && decide (0 ≤ z.b)) || (decide (0 ≤ z.a) && decide (0 < z.b)) ||
  (decide (0 < z.a) && decide (z.b < 0) && decide (5 * (z.b * z.b) < z.a * z.a)) ||
  (decide (z.a < 0) && decide (0 < z.b) && decide (z.a * z.a < 5 * (z.b * z.b)))

/-- Test for `0 ≤ a + b√5`. -/
def nn (z : Q5) : Bool := (decide (z.a = 0) && decide (z.b = 0)) || z.ps

theorem ps_sound {z : Q5} (h : z.ps = true) : 0 < z.val := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hs := sqrt5_sq
  simp only [ps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold val
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · have h1' : (0 : ℝ) < z.a := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ z.b := by exact_mod_cast h2
    positivity
  · have h1' : (0 : ℝ) ≤ z.a := by exact_mod_cast h1
    have h2' : (0 : ℝ) < z.b := by exact_mod_cast h2
    positivity
  · have h1' : (0 : ℝ) < z.a := by exact_mod_cast h1
    have h3' : (5 : ℝ) * (z.b * z.b) < z.a * z.a := by exact_mod_cast h3
    have : (-(z.b * √5) : ℝ) < z.a := by
      apply lt_of_pow_lt_pow_left₀ 2 h1'.le
      nlinarith
    linarith
  · have h2' : (0 : ℝ) < z.b := by exact_mod_cast h2
    have h3' : (z.a : ℝ) * z.a < 5 * (z.b * z.b) := by exact_mod_cast h3
    have : (-z.a : ℝ) < z.b * √5 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      nlinarith
    linarith

theorem nn_sound {z : Q5} (h : z.nn = true) : 0 ≤ z.val := by
  simp only [nn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · simp [val, h1, h2]
  · exact (ps_sound h).le

end Q5

open Q5

/-- A point with coordinates in `ℚ(√5)`. -/
abbrev Pt5 : Type := Q5 × Q5

/-- The real point. -/
noncomputable def Pt5.val (v : Pt5) : Point := (v.1.val, v.2.val)

/-! ## One guard, one cell, the cell on the right of the guard -/

/-- The segment from `g` to `v` has at abscissa `c` a height between `lo` and `hi` (cleared of
denominators; `c` lies between the two abscissas). -/
def condOK (g : Pt5) (c lo hi : ℚ) (v : Pt5) : Bool :=
  (((ofQ hi).sub g.2 |>.mul (v.1.sub g.1)).sub ((v.2.sub g.2).mul ((ofQ c).sub g.1))).nn &&
  (((v.2.sub g.2).mul ((ofQ c).sub g.1)).sub ((ofQ lo).sub g.2 |>.mul (v.1.sub g.1))).nn

/-- At the end of `b` nearer to the guard the segments have the right height. -/
def nearOK (g : Pt5) (xa : Q5) (vs : List Pt5) (b : Box) : Bool :=
  ((g.2.sub (ofQ b.lo)).nn && ((ofQ b.hi).sub g.2).nn) ||
  (((ofQ b.x0).sub g.1).ps && (xa.sub (ofQ b.x0)).nn && vs.all (condOK g b.x0 b.lo b.hi))

/-- Guard `g` sees the cell with corners `vs` in slab `j`; `xa` is the left end of the cell and `S`
the list of all slabs. -/
def rightOK (S : List Box) (j : Box) (g : Pt5) (xa : Q5) (vs : List Pt5) : Bool :=
  nearOK g xa vs j &&
  S.all fun b => (g.1.sub (ofQ b.x1)).ps || decide (j.x0 ≤ b.x0) ||
    ((xa.sub (ofQ b.x1)).nn && ((ofQ b.x1).sub g.1).nn && nearOK g xa vs b &&
      vs.all (condOK g b.x1 b.lo b.hi))

/-- `p` satisfies every affine inequality that holds at the points `vs` (so it is in their convex
hull). -/
def InHull (vs : List Pt5) (p : Point) : Prop :=
  ∀ α β γ : ℝ, (∀ v ∈ vs, 0 ≤ α + β * v.1.val + γ * v.2.val) → 0 ≤ α + β * p.1 + γ * p.2

theorem condOK_sound {g : Pt5} {c lo hi : ℚ} {vs : List Pt5} (h : vs.all (condOK g c lo hi) = true)
    {p : Point} (hp : InHull vs p) :
    (p.2 - g.2.val) * (c - g.1.val) ≤ (hi - g.2.val) * (p.1 - g.1.val) ∧
      (lo - g.2.val) * (p.1 - g.1.val) ≤ (p.2 - g.2.val) * (c - g.1.val) := by
  rw [List.all_eq_true] at h
  constructor
  · have := hp (-(hi - g.2.val) * g.1.val + g.2.val * (c - g.1.val)) (hi - g.2.val) (-(c - g.1.val)) (by
      intro v hv
      have := h v hv
      simp only [condOK, Bool.and_eq_true] at this
      have := nn_sound this.1
      simp only [val_sub, val_mul, val_ofQ] at this
      linarith)
    linarith
  · have := hp ((lo - g.2.val) * g.1.val - g.2.val * (c - g.1.val)) (-(lo - g.2.val)) (c - g.1.val) (by
      intro v hv
      have := h v hv
      simp only [condOK, Bool.and_eq_true] at this
      have := nn_sound this.2
      simp only [val_sub, val_mul, val_ofQ] at this
      linarith)
    linarith

/-- An affine function that is nonnegative at both ends is nonnegative between them. -/
theorem affine_between {A B z0 z1 z : ℝ} (h0 : 0 ≤ A - B * z0) (h1 : 0 ≤ A - B * z1) (hz0 : z0 ≤ z)
    (hz1 : z ≤ z1) : 0 ≤ A - B * z := by
  rcases le_total 0 B with hB | hB
  · have := mul_le_mul_of_nonneg_left hz1 hB; linarith
  · have := mul_le_mul_of_nonpos_left hz0 hB; linarith

/-- Heights between two ends: the common step for the near and the far end of a slab. -/
theorem height_between {D t gy py lo hi z0 z1 : ℝ} (hD : 0 < D)
    (a0 : (py - gy) * z0 ≤ (hi - gy) * D) (b0 : (lo - gy) * D ≤ (py - gy) * z0)
    (a1 : (py - gy) * z1 ≤ (hi - gy) * D) (b1 : (lo - gy) * D ≤ (py - gy) * z1)
    (h0 : z0 ≤ t * D) (h1 : t * D ≤ z1) : lo ≤ gy + t * (py - gy) ∧ gy + t * (py - gy) ≤ hi := by
  constructor
  · have := affine_between (A := -((lo - gy) * D)) (B := -(py - gy)) (by linarith) (by linarith) h0 h1
    have h : 0 ≤ (gy + t * (py - gy) - lo) * D := by linarith
    linarith [nonneg_of_mul_nonneg_left h hD]
  · have := affine_between (A := (hi - gy) * D) (B := py - gy) (by linarith) (by linarith) h0 h1
    have h : 0 ≤ (hi - (gy + t * (py - gy))) * D := by linarith
    linarith [nonneg_of_mul_nonneg_left h hD]

theorem nearOK_sound {g : Pt5} {xa : Q5} {vs : List Pt5} {b : Box} (h : nearOK g xa vs b = true)
    {p : Point} (hp : InHull vs p) (hpx : xa.val ≤ p.1) :
    ((b.lo : ℝ) ≤ g.2.val ∧ g.2.val ≤ b.hi) ∨
      (g.1.val < b.x0 ∧ (b.x0 : ℝ) ≤ p.1 ∧
        (p.2 - g.2.val) * (b.x0 - g.1.val) ≤ (b.hi - g.2.val) * (p.1 - g.1.val) ∧
        (b.lo - g.2.val) * (p.1 - g.1.val) ≤ (p.2 - g.2.val) * (b.x0 - g.1.val)) := by
  simp only [nearOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have h1 := nn_sound h1
    have h2 := nn_sound h2
    simp only [val_sub, val_ofQ] at h1 h2
    exact Or.inl ⟨by linarith, by linarith⟩
  · have h1 := ps_sound h1
    have h2 := nn_sound h2
    simp only [val_sub, val_ofQ] at h1 h2
    exact Or.inr ⟨by linarith, by linarith, condOK_sound h3 hp⟩

/-- **Correctness for one cell on the right of the guard.** -/
theorem rightOK_sound {S : List Box} {j : Box} {g : Pt5} {xa : Q5} {vs : List Pt5}
    (h : rightOK S j g xa vs = true) {p : Point} (hp : InHull vs p) (hgx : g.1.val ≤ xa.val)
    (hpx : xa.val ≤ p.1) (hj : j.Mem p)
    (hS : ∀ x : ℝ, g.1.val ≤ x → x ≤ p.1 → ∃ b ∈ S, (b.x0 : ℝ) ≤ x ∧ x ≤ b.x1) :
    ∀ q ∈ ArtGallery.segment g.val p, ∃ b ∈ j :: S, b.Mem q := by
  rintro _ ⟨t, t0, t1, rfl⟩
  simp only [rightOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hn, hall⟩ := h
  obtain ⟨j1, j2, j3, j4⟩ := hj
  obtain ⟨D, hD⟩ : ∃ D, D = p.1 - g.1.val := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by linarith
  have tD0 : 0 ≤ t * D := mul_nonneg t0 D0
  have tD1 : t * D ≤ D := by nlinarith
  show ∃ b ∈ j :: S, b.Mem (g.1.val + t * (p.1 - g.1.val), g.2.val + t * (p.2 - g.2.val))
  rw [← hD]
  by_cases hq : (j.x0 : ℝ) ≤ g.1.val + t * D
  · -- the point is in the slab of the cell
    refine ⟨j, by simp, hq, by simp only; linarith, ?_⟩
    simp only
    rcases nearOK_sound hn hp hpx with ⟨n1, n2⟩ | ⟨n1, n2, n3, n4⟩
    · constructor <;> nlinarith
    · rw [← hD] at n3 n4
      refine height_between (D := D) (z0 := j.x0 - g.1.val) (z1 := D) (by linarith) n3 n4 ?_ ?_
        (by linarith) tD1
      · exact mul_le_mul_of_nonneg_right (by linarith) D0
      · exact mul_le_mul_of_nonneg_right (by linarith) D0
  · -- the point is in a slab between the guard and the cell
    push Not at hq
    have Dp : 0 < D := by
      rcases D0.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hq; linarith
    obtain ⟨b, hb, b1, b2⟩ := hS (g.1.val + t * D) (by linarith) (by linarith)
    refine ⟨b, by simp [hb], b1, b2, ?_⟩
    simp only
    rcases hall b hb with (h1 | h1) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · have := ps_sound h1
      simp only [val_sub, val_ofQ] at this
      linarith
    · have : (j.x0 : ℝ) ≤ b.x0 := by exact_mod_cast (of_decide_eq_true h1)
      linarith
    · obtain ⟨f1, f2⟩ := condOK_sound (List.all_eq_true.2 h4) hp
      rw [← hD] at f1 f2
      rcases nearOK_sound h3 hp hpx with ⟨n1, n2⟩ | ⟨n1, n2, n3, n4⟩
      · refine height_between (D := D) (z0 := 0) (z1 := b.x1 - g.1.val) Dp ?_ ?_ f1 f2 tD0 (by linarith)
        · rw [mul_zero]; exact mul_nonneg (by linarith) D0
        · rw [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) D0
      · rw [← hD] at n3 n4
        exact height_between (D := D) (z0 := b.x0 - g.1.val) (z1 := b.x1 - g.1.val) Dp n3 n4 f1 f2
          (by linarith) (by linarith)

end AGP50
