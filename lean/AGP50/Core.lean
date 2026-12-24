module

public import AGP50.Identities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The algebraic core, part 2

`s` is the height of the left guard, `(x, y)` the middle guard, `e` the height of the right guard.
The five sight-line conditions of the five pockets, with the crude ranges, have one real solution.
-/

@[expose] public section

namespace AGP50

theorem sqrt5_sq : (√5 : ℝ)^2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_lo : (2.236 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem sqrt5_hi : (√5 : ℝ) < 2.2361 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem lower_of_mul {B h t c : ℝ} (h0 : 0 < h) (H : t ≤ B * h) (hc : c * h < t) : c < B :=
  lt_of_mul_lt_mul_right (hc.trans_le H) h0.le

/-- Adding two sight-line conditions with nonnegative multipliers. -/
theorem comb {A B m a b N Z : ℝ} (hA : 0 ≤ A + m) (hB : 0 ≤ B - m) (Ta : 0 ≤ a) (Tb : 0 ≤ b)
    (I : (B - m) * a + (A + m) * b = -(A + B) * Z + N) : (A + B) * Z ≤ N := by
  have h1 := mul_nonneg hB Ta
  have h2 := mul_nonneg hA Tb
  linarith only [h1, h2, I]

/-- Three half-planes whose only common point is the origin, with the square terms. -/
theorem finish {A B C D E m1 m2 m3 c1 c2 c3 X Y S F w1 w2 w3 : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E)
    (h13 : 0 < -m1 - m3) (h23 : 0 < m2 + m3) (c1n : c1 < 0) (c2n : c2 < 0) (c3n : c3 < 0)
    (w1p : 0 < w1) (w2p : 0 < w2) (w3p : 0 < w3)
    (J1 : (A + B) * (X - m1 * Y) ≤ c1 * S^2 * w1)
    (J2 : (C + B) * (X - m2 * Y) ≤ c2 * S^2 * w2)
    (J3 : (D + E) * (-X - m3 * Y) ≤ c3 * F^2 * w3) : X = 0 ∧ Y = 0 ∧ S = 0 ∧ F = 0 := by
  have N1 : c1 * S^2 * w1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg c1n.le (sq_nonneg _)) w1p.le
  have N2 : c2 * S^2 * w2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg c2n.le (sq_nonneg _)) w2p.le
  have N3 : c3 * F^2 * w3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg c3n.le (sq_nonneg _)) w3p.le
  have K1 : X - m1 * Y ≤ 0 := nonpos_of_mul_nonpos_right (J1.trans N1) (add_pos hA hB)
  have K2 : X - m2 * Y ≤ 0 := nonpos_of_mul_nonpos_right (J2.trans N2) (add_pos hC hB)
  have K3 : -X - m3 * Y ≤ 0 := nonpos_of_mul_nonpos_right (J3.trans N3) (add_pos hD hE)
  have Y0 : Y = 0 := by
    apply le_antisymm
    · refine nonpos_of_mul_nonpos_right (a := -m1 - m3) ?_ h13
      linarith only [K1, K3]
    · rw [← neg_nonpos]
      refine nonpos_of_mul_nonpos_right (a := m2 + m3) ?_ h23
      linarith only [K2, K3]
  subst Y0
  have X0 : X = 0 := le_antisymm (by linarith only [K1]) (by linarith only [K3])
  subst X0
  have sq0 : ∀ {c T w z : ℝ}, c < 0 → 0 < w → z * (0 - 0) ≤ c * T^2 * w → T = 0 := by
    intro c T w z hc hw h
    by_contra hT
    have h1 : 0 < T^2 := by positivity
    have h2 : c * T^2 * w < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc h1) hw
    linarith only [h, h2]
  refine ⟨rfl, rfl, sq0 (z := A + B) c1n w1p ?_, sq0 (z := D + E) c3n w3p ?_⟩
  · linarith only [J1]
  · linarith only [J3]

set_option maxHeartbeats 1000000 in
/-- **Algebraic core.**  The five pocket conditions have exactly one solution. -/
theorem core (s x y e : ℝ) (hx1 : -11/5 ≤ x) (hx2 : x ≤ -8/5)
    (hs1 : -27/5 < s) (hs2 : s ≤ 2/5) (hy1 : -27/5 < y) (hy2 : y ≤ 3)
    (he1 : -37/4 < e) (he2 : e < 29/4)
    (T1 : (211279/280400) / (23/2 - s) + (x + 52/5) / (23/2 - y) ≤ 5357/5608)
    (LB : (61313/6484) / (s + 27/5) + (x + 43/5) / (y + 27/5) ≤ 17721/6484)
    (T0 : (155281/8564) / (47/5 - s) + (x + 14/5) / (47/5 - y) ≤ 17193/8564)
    (RT : (7/4 - x) / (29/4 - y) + (697/88) / (29/4 - e) ≤ 45/22)
    (RB : (8 - x) / (y + 37/4) + (237/22) / (e + 37/4) ≤ 125/66) :
    s = -2 + 4/5 * √5 ∧ x = 17/4 - 11/4 * √5 ∧ y = -19/4 + 3 * √5 ∧ e = 11/4 - 3/5 * √5 := by
  have hr := sqrt5_sq
  have hr1 := sqrt5_lo
  have hr2 := sqrt5_hi
  set r : ℝ := √5 with hrdef
  -- the reciprocals
  obtain ⟨p, hp⟩ : ∃ p, p = (23/2 - s)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (s + 27/5)⁻¹ := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, p = (47/5 - s)⁻¹ := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p, p = (29/4 - e)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ q, q = (e + 37/4)⁻¹ := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact inv_pos.2 (by linarith)
  have q0 : 0 < q := by rw [hq]; exact inv_pos.2 (by linarith)
  have p20 : 0 < p2 := by rw [hp2]; exact inv_pos.2 (by linarith)
  have p30 : 0 < p3 := by rw [hp3]; exact inv_pos.2 (by linarith)
  have q30 : 0 < q3 := by rw [hq3]; exact inv_pos.2 (by linarith)
  have Hp : (23/2 - s) * p = 1 := by rw [hp]; exact mul_inv_cancel₀ (by linarith)
  have Hq : (s + 27/5) * q = 1 := by rw [hq]; exact mul_inv_cancel₀ (by linarith)
  have Hp2 : (47/5 - s) * p2 = 1 := by rw [hp2]; exact mul_inv_cancel₀ (by linarith)
  have Hp3 : (29/4 - e) * p3 = 1 := by rw [hp3]; exact mul_inv_cancel₀ (by linarith)
  have Hq3 : (e + 37/4) * q3 = 1 := by rw [hq3]; exact mul_inv_cancel₀ (by linarith)
  rw [div_eq_mul_inv, ← hp] at T1
  rw [div_eq_mul_inv, ← hq] at LB
  rw [div_eq_mul_inv, ← hp2] at T0
  rw [add_comm, div_eq_mul_inv, ← hp3] at RT
  rw [add_comm, div_eq_mul_inv, ← hq3] at RB
  -- the five conditions, linear in `(x, y)`
  have T1' : 0 ≤ (5357/5608 - 211279/280400 * p) * (23/2 - y) - (1 * x + (52/5)) := by
    have h : (x + 52/5) / (23/2 - y) ≤ 5357/5608 - 211279/280400 * p := by linarith
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have LB' : 0 ≤ (17721/6484 - 61313/6484 * q) * (y + 27/5) - (1 * x + (43/5)) := by
    have h : (x + 43/5) / (y + 27/5) ≤ 17721/6484 - 61313/6484 * q := by linarith
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have T0' : 0 ≤ (17193/8564 - 155281/8564 * p2) * (47/5 - y) - (1 * x + (14/5)) := by
    have h : (x + 14/5) / (47/5 - y) ≤ 17193/8564 - 155281/8564 * p2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have RT' : 0 ≤ (45/22 - 697/88 * p3) * (29/4 - y) - ((-1) * x + (7/4)) := by
    have h : (7/4 - x) / (29/4 - y) ≤ 45/22 - 697/88 * p3 := by linarith
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have RB' : 0 ≤ (125/66 - 237/22 * q3) * (y + 37/4) - ((-1) * x + 8) := by
    have h : (8 - x) / (y + 37/4) ≤ 125/66 - 237/22 * q3 := by linarith
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have I1 := tan1 r s p q x y hr Hp Hq
  have I2 := tan2 r s p2 q x y hr Hp2 Hq
  have I3 := tan3 r e p3 q3 x y hr Hp3 Hq3
  -- bounds on the five coefficients
  have hA : 0.88 < 5357/5608 - 211279/280400 * p := by
    have : p ≤ 0.0901 := by
      rw [hp]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    linarith
  have hB := lower_of_mul (c := 0.7) (by linarith) (sub_nonneg.1 LB') (by linarith)
  have hC := lower_of_mul (c := 0) (by linarith) (sub_nonneg.1 T0') (by linarith)
  have hD := lower_of_mul (c := 0) (by linarith) (sub_nonneg.1 RT') (by linarith)
  have hE := lower_of_mul (c := 0.7) (by linarith) (sub_nonneg.1 RB') (by linarith)
  have J1 := comb (by linarith only [hA, hr1]) (by linarith only [hB, hr2]) T1' LB' I1
  have J2 := comb (by linarith only [hC, hr1]) (by linarith only [hB, hr2]) T0' LB' I2
  have J3 := comb (by linarith only [hD, hr2]) (by linarith only [hE, hr1]) RT' RB' I3
  have G := finish (X := x - (17/4 - 11/4 * r)) (Y := y - (-19/4 + 3 * r))
    (S := s - (-2 + 4/5 * r)) (F := e - (11/4 - 3/5 * r))
    (A := 5357/5608 - 211279/280400 * p) (B := 17721/6484 - 61313/6484 * q)
    (C := 17193/8564 - 155281/8564 * p2) (D := 45/22 - 697/88 * p3) (E := 125/66 - 237/22 * q3)
    (m1 := (3952848338625080713/407600657126564002516) * r + (-357372053179420162453/407600657126564002516))
    (m2 := (286285903274867419/2096286939238797776) * r + (-112894071795498213/2096286939238797776))
    (m3 := (-3195864/15227531) * r + (113815753/182730372))
    (c1 := (-21234148314857544587157/65216105140250240402560) * r + (-183766086684399012075737/65216105140250240402560))
    (c2 := (-131508974335198597291/16770295513910382208) * r + (-798219659580486549483/16770295513910382208))
    (c3 := (-18306960/15227531) * r + (-2114212905/60910124))
    (by linarith only [hA]) (by linarith only [hB]) hC hD (by linarith only [hE])
    (by linarith only [hr1, hr2]) (by linarith only [hr1, hr2])
    (by linarith only [hr1]) (by linarith only [hr1]) (by linarith only [hr1])
    (mul_pos p0 q0) (mul_pos p20 q0) (mul_pos p30 q30)
    (le_of_eq_of_le (by ring) (J1.trans_eq (by ring)))
    (le_of_eq_of_le (by ring) (J2.trans_eq (by ring)))
    (le_of_eq_of_le (by ring) (J3.trans_eq (by ring)))
  obtain ⟨g1, g2, g3, g4⟩ := G
  exact ⟨sub_eq_zero.1 g3, sub_eq_zero.1 g1, sub_eq_zero.1 g2, sub_eq_zero.1 g4⟩

theorem irrational_sqrt5 : Irrational √5 := by
  simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)

/-- `a + b √5` with rational `a` and rational `b ≠ 0` is not rational. -/
theorem not_rat {a b c : ℚ} (hb : b ≠ 0) : (a : ℝ) + b * √5 ≠ c := by
  intro h
  apply irrational_sqrt5
  refine ⟨(c - a) / b, ?_⟩
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linarith

/-- The four values of `core` are irrational. -/
theorem core_values_irrational : Irrational (-2 + 4/5 * √5) ∧ Irrational (17/4 - 11/4 * √5) ∧
    Irrational (-19/4 + 3 * √5) ∧ Irrational (11/4 - 3/5 * √5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨c, hc⟩
  · exact not_rat (a := -2) (b := 4/5) (c := c) (by norm_num) (by push_cast; exact hc.symm)
  · exact not_rat (a := 17/4) (b := -11/4) (c := c) (by norm_num) (by push_cast; linarith)
  · exact not_rat (a := -19/4) (b := 3) (c := c) (by norm_num) (by push_cast; exact hc.symm)
  · exact not_rat (a := 11/4) (b := -3/5) (c := c) (by norm_num) (by push_cast; linarith)

end AGP50
