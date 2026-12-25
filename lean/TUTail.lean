import TUNumbers
/-! The tail of the Jacobi matrices: `0 < c_N(M) ≤ 0.3421` for `N ≥ 64`, `M ≤ 47`, and `c_N(M) → 1/4`.

With `L = N + 1`, `y = 1/L` everything is divided by powers of `L^(1/4)`. In the paper `a = A₊`, `b = A₋`, `P = ϖ₊`, `Q = ϖ₋`,
`r = u₂/u₁`, `e1 = ε₁`, `e2 = ε₂`, and `ff` is `f`. All estimates are inequalities between polynomials in `y`. -/
open Filter Topology
namespace TU

theorem cast_succ' (N : ℕ) : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := Nat.cast_succ N

theorem Del_succ (N : ℕ) : Del (N + 1) = v (N + 2) - v (N + 1) := rfl

theorem pow_small {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 65) (n : ℕ) : y ^ (n + 1) ≤ y ^ n / 65 := by
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0.le n)
  rw [pow_succ]
  linarith

/-- Powers of a number `0 < y ≤ 1/65`, as input for linear arithmetic. -/
structure Small (y : ℝ) : Prop where
  h0 : 0 < y
  h1 : y ≤ 1 / 65
  h2 : y ^ 2 ≤ y / 65
  h3 : y ^ 3 ≤ y ^ 2 / 65
  h4 : y ^ 4 ≤ y ^ 3 / 65
  h5 : y ^ 5 ≤ y ^ 4 / 65
  h6 : y ^ 6 ≤ y ^ 5 / 65
  h7 : y ^ 7 ≤ y ^ 6 / 65
  h8 : y ^ 8 ≤ y ^ 7 / 65
  h9 : y ^ 9 ≤ y ^ 8 / 65
  h10 : y ^ 10 ≤ y ^ 9 / 65
  h11 : y ^ 11 ≤ y ^ 10 / 65
  h12 : y ^ 12 ≤ y ^ 11 / 65
  h13 : y ^ 13 ≤ y ^ 12 / 65
  h14 : y ^ 14 ≤ y ^ 13 / 65
  h15 : y ^ 15 ≤ y ^ 14 / 65
  h16 : y ^ 16 ≤ y ^ 15 / 65
  h17 : 0 < y ^ 16

theorem small {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 65) : Small y where
  h0 := h0
  h1 := h1
  h2 := by
    have h := pow_small h0 h1 1
    rw [pow_one] at h
    exact h
  h3 := pow_small h0 h1 2
  h4 := pow_small h0 h1 3
  h5 := pow_small h0 h1 4
  h6 := pow_small h0 h1 5
  h7 := pow_small h0 h1 6
  h8 := pow_small h0 h1 7
  h9 := pow_small h0 h1 8
  h10 := pow_small h0 h1 9
  h11 := pow_small h0 h1 10
  h12 := pow_small h0 h1 11
  h13 := pow_small h0 h1 12
  h14 := pow_small h0 h1 13
  h15 := pow_small h0 h1 14
  h16 := pow_small h0 h1 15
  h17 := pow_pos h0 16

/-- The scaled quantities and their defining equations. -/
structure Scaled (y a b P Q r e1 e2 : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  b_le : b ≤ 1
  P_pos : 0 < P
  Q_pos : 0 < Q
  r_pos : 0 < r
  ha : (1 + a) ^ 4 = 1 + y
  hb : (1 - b) ^ 4 = 1 - y
  hP : P ^ 4 = 4 + 2 * y
  hQ : Q ^ 4 = 4 - 2 * y
  hr : r * (b * Q) = a * P
  he1 : e1 * (2 - y) = y
  he2 : e2 * (2 + y) = y

section bounds
variable {y a b P Q r e1 e2 : ℝ}

theorem a_lower (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    y / 4 - 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 - y ^ 4 / 25 ≤ a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have ha0 := h.a_pos
  have k : (1 + (y / 4 - 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 - y ^ 4 / 25)) ^ 4 ≤ (1 + a) ^ 4 := by
    rw [h.ha]
    linarith
  have k2 := le_of_pow_le_pow_left₀ four_ne_zero (by linarith) k
  linarith

theorem a_upper (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    a ≤ y / 4 - 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 - y ^ 4 / 30 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k : (1 + a) ^ 4 ≤ (1 + (y / 4 - 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 - y ^ 4 / 30)) ^ 4 := by
    rw [h.ha]
    linarith
  have k2 := le_of_pow_le_pow_left₀ four_ne_zero (by linarith) k
  linarith

theorem b_lower (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    y / 4 + 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 + y ^ 4 / 30 ≤ b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k : (1 - b) ^ 4 ≤ (1 - (y / 4 + 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 + y ^ 4 / 30)) ^ 4 := by
    rw [h.hb]
    linarith
  have k2 := le_of_pow_le_pow_left₀ four_ne_zero (by linarith) k
  linarith

theorem b_upper (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    b ≤ y / 4 + 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 + y ^ 4 / 25 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have hb1 := h.b_le
  have k : (1 - (y / 4 + 3 * y ^ 2 / 32 + 7 * y ^ 3 / 128 + y ^ 4 / 25)) ^ 4 ≤ (1 - b) ^ 4 := by
    rw [h.hb]
    linarith
  have k2 := le_of_pow_le_pow_left₀ four_ne_zero (by linarith) k
  linarith

/-- The quotient `R = P/Q`, with `R^4 (2 - y) = 2 + y`. -/
theorem R_exists (h : Scaled y a b P Q r e1 e2) :
    ∃ R : ℝ, 0 < R ∧ P = R * Q ∧ R ^ 4 * (2 - y) = 2 + y ∧ r * b = a * R := by
  have hQ := h.Q_pos
  refine ⟨P / Q, div_pos h.P_pos hQ, (div_mul_cancel₀ P hQ.ne').symm, ?_, ?_⟩
  · have k : P / Q * Q = P := div_mul_cancel₀ P hQ.ne'
    generalize P / Q = R at k ⊢
    have k1 : R ^ 4 * Q ^ 4 = P ^ 4 := by rw [← mul_pow, k]
    rw [h.hQ, h.hP] at k1
    linarith
  · have k : P / Q * Q = P := div_mul_cancel₀ P hQ.ne'
    generalize P / Q = R at k ⊢
    refine mul_right_cancel₀ hQ.ne' ?_
    calc r * b * Q = r * (b * Q) := by ring
      _ = a * P := h.hr
      _ = a * (R * Q) := by rw [k]
      _ = a * R * Q := by ring

theorem R_upper (hy : Small y) {R : ℝ} (hR : R ^ 4 * (2 - y) = 2 + y) :
    R ≤ 1 + y / 4 + y ^ 2 / 32 + y ^ 3 / 30 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k : R ^ 4 * (2 - y) ≤ (1 + y / 4 + y ^ 2 / 32 + y ^ 3 / 30) ^ 4 * (2 - y) := by
    rw [hR]
    linarith
  exact le_of_pow_le_pow_left₀ four_ne_zero (by linarith) (le_of_mul_le_mul_right k (by linarith))

theorem R_lower (hy : Small y) {R : ℝ} (hR0 : 0 < R) (hR : R ^ 4 * (2 - y) = 2 + y) :
    1 + y / 4 + y ^ 2 / 32 + y ^ 3 / 50 ≤ R := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k : (1 + y / 4 + y ^ 2 / 32 + y ^ 3 / 50) ^ 4 * (2 - y) ≤ R ^ 4 * (2 - y) := by
    rw [hR]
    linarith
  exact le_of_pow_le_pow_left₀ four_ne_zero hR0.le (le_of_mul_le_mul_right k (by linarith))

theorem r_upper (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    r ≤ 1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 10 := by
  obtain ⟨R, hR0, -, hR, hrb⟩ := R_exists h
  have ka := a_upper hy h
  have kb := b_lower hy h
  have kR := R_upper hy hR
  have ha0 := h.a_pos
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k1 := mul_le_mul ka kR hR0.le (by linarith)
  have k2 := mul_le_mul_of_nonneg_left kb
    (show (0 : ℝ) ≤ 1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 10 by linarith)
  refine le_of_mul_le_mul_right ?_ h.b_pos
  rw [hrb]
  refine k1.trans (le_trans ?_ k2)
  linarith

theorem r_lower (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 4 ≤ r := by
  obtain ⟨R, hR0, -, hR, hrb⟩ := R_exists h
  have ka := a_lower hy h
  have kb := b_upper hy h
  have kR := R_lower hy hR0 hR
  have ha0 := h.a_pos
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k1 := mul_le_mul ka kR (by linarith) ha0.le
  have k2 := mul_le_mul_of_nonneg_left kb
    (show (0 : ℝ) ≤ 1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 4 by linarith)
  refine le_of_mul_le_mul_right ?_ h.b_pos
  rw [hrb]
  refine k2.trans (le_trans ?_ k1)
  linarith

theorem e1_bounds (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    y / 2 + y ^ 2 / 4 ≤ e1 ∧ e1 ≤ y / 2 + y ^ 2 / 4 + y ^ 3 / 7 := by
  have h12 := h.he1
  have hy3 := pow_pos hy.h0 3
  have hy4 := pow_pos hy.h0 4
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hy
  constructor
  · refine le_of_mul_le_mul_right ?_ (show 0 < 2 - y by linarith)
    rw [h12]
    linarith
  · refine le_of_mul_le_mul_right ?_ (show 0 < 2 - y by linarith)
    rw [h12]
    linarith

theorem e2_bounds (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    y / 2 - y ^ 2 / 4 ≤ e2 ∧ e2 ≤ y / 2 - y ^ 2 / 4 + y ^ 3 / 8 := by
  have h12 := h.he2
  have hy3 := pow_pos hy.h0 3
  have hy4 := pow_pos hy.h0 4
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hy
  constructor
  · refine le_of_mul_le_mul_right ?_ (show 0 < 2 + y by linarith)
    rw [h12]
    linarith
  · refine le_of_mul_le_mul_right ?_ (show 0 < 2 + y by linarith)
    rw [h12]
    linarith

/-- The function `f` of the paper, `√L β_N = u₁^2 L^(1/4) f`. -/
def ff (a b P Q r e1 e2 : ℝ) : ℝ :=
  r * (-a * (1 + (1 + e2) * r) + (P - (1 + a)) * (1 - r) + (P - 1) * ((1 - e1) - (1 + e2) * r))
    - (-b * (r + (1 - e1)) + (Q - (1 - b)) * (1 - r) + (Q - 1) * ((1 - e1) - (1 + e2) * r))

/-- The form of the paper, with `g_0` in the first two lines and `ϱ = 1 - r`. -/
theorem ff_eq (a b P Q r e1 e2 : ℝ) : ff a b P Q r e1 e2
    = 2 * (b - a) - (e2 * a + e1 * b) - (1 - r) * (2 * (b - a) + e1 + e2 - 2 * (e2 * a))
      + (1 - r) ^ 2 * (2 + (e2 - e2 * a))
      - (Q - r * P) * (2 - e1 - r * (2 + e2)) := by
  unfold ff
  ring

/-- The first factor of the last term of `f`. -/
theorem X_bounds (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    0 ≤ Q - r * P ∧ Q - r * P ≤ y / 2 := by
  obtain ⟨R, hR0, hPR, hR, -⟩ := R_exists h
  have k1 := r_upper hy h
  have k2 := r_lower hy h
  have k3 := R_upper hy hR
  have k4 := R_lower hy hR0 hR
  have hQ0 := h.Q_pos
  have hr0 := h.r_pos
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have hQ : Q ≤ 3 / 2 := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) ?_
    have k0 : (3 / 2 : ℝ) ^ 4 = 81 / 16 := by norm_num
    rw [h.hQ, k0]
    linarith
  have k5 : r * R ≤ 1 := by
    have k6 := mul_le_mul k1 k3 hR0.le (by linarith)
    linarith
  have k7 : 1 - y / 3 ≤ r * R := by
    have k8 := mul_le_mul k2 k4 (by linarith) hr0.le
    linarith
  have e : Q - r * P = Q * (1 - r * R) := by rw [hPR]; ring
  rw [e]
  refine ⟨mul_nonneg hQ0.le (by linarith), ?_⟩
  have k9 := mul_le_mul hQ (show 1 - r * R ≤ y / 3 by linarith) (by linarith)
    (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  linarith

/-- The second factor of the last term of `f`: the terms of order `1`, `y`, `y^2` cancel. -/
theorem Y_bounds (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    -y ^ 3 ≤ 2 - e1 - r * (2 + e2) ∧ 2 - e1 - r * (2 + e2) ≤ y ^ 3 := by
  have k1 := r_upper hy h
  have k2 := r_lower hy h
  obtain ⟨k3, k4⟩ := e1_bounds hy h
  obtain ⟨k5, k6⟩ := e2_bounds hy h
  have hr0 := h.r_pos
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have k7 := mul_le_mul k1 (show 2 + e2 ≤ 2 + (y / 2 - y ^ 2 / 4 + y ^ 3 / 8) by linarith)
    (by linarith) (by linarith)
  have k8 := mul_le_mul k2 (show 2 + (y / 2 - y ^ 2 / 4) ≤ 2 + e2 by linarith)
    (by linarith) hr0.le
  constructor
  · linarith
  · linarith

theorem XY_bounds (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    -(y ^ 4 / 2) ≤ (Q - r * P) * (2 - e1 - r * (2 + e2))
      ∧ (Q - r * P) * (2 - e1 - r * (2 + e2)) ≤ y ^ 4 / 2 := by
  obtain ⟨hX0, hX1⟩ := X_bounds hy h
  obtain ⟨hY0, hY1⟩ := Y_bounds hy h
  have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy.h0.le 3
  generalize Q - r * P = X at hX0 hX1 ⊢
  generalize 2 - e1 - r * (2 + e2) = Y at hY0 hY1 ⊢
  have k1 := mul_le_mul_of_nonneg_left hY0 hX0
  have k2 := mul_le_mul_of_nonneg_left hY1 hX0
  have k3 := mul_le_mul_of_nonneg_right hX1 hy3
  constructor
  · linarith
  · linarith

/-- Upper estimates of `f`. -/
theorem ff_upper (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    ff a b P Q r e1 e2 ≤ 63 / 500 * y ^ 2 ∧ ff a b P Q r e1 e2 ≤ y ^ 2 / 8 + y ^ 3 := by
  have a1 := a_lower hy h
  have a2 := a_upper hy h
  have b1 := b_lower hy h
  have b2 := b_upper hy h
  have r1 := r_lower hy h
  have r2 := r_upper hy h
  obtain ⟨c1, c2⟩ := e1_bounds hy h
  obtain ⟨d1, d2⟩ := e2_bounds hy h
  obtain ⟨x1, x2⟩ := XY_bounds hy h
  have ha0 := h.a_pos
  have hb0 := h.b_pos
  rw [ff_eq]
  generalize (Q - r * P) * (2 - e1 - r * (2 + e2)) = Z at x1 x2 ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have m1 := mul_le_mul d1 a1 (by linarith) (by linarith)
  have m2 := mul_le_mul c1 b1 (by linarith) (by linarith)
  have m3 := mul_le_mul d2 a2 ha0.le (by linarith)
  generalize e2 * a = ea at m1 m3 ⊢
  generalize e1 * b = eb at m2 ⊢
  have m4 := mul_le_mul
    (show 1 - (1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 10) ≤ 1 - r by linarith)
    (show y ≤ 2 * (b - a) + e1 + e2 - 2 * ea by linarith) h0.le (by linarith)
  have m5 := mul_le_mul
    (pow_le_pow_left₀ (by linarith)
      (show 1 - r ≤ 1 - (1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 4) by linarith) 2)
    (show 2 + (e2 - ea) ≤ 2 + (y / 2 - y ^ 2 / 4 + y ^ 3 / 8) by linarith)
    (by linarith) (sq_nonneg _)
  generalize (1 - r) * (2 * (b - a) + e1 + e2 - 2 * ea) = Z1 at m4 ⊢
  generalize (1 - r) ^ 2 * (2 + (e2 - ea)) = Z2 at m5 ⊢
  constructor
  · linarith
  · linarith

/-- Lower estimates of `f`. -/
theorem ff_lower (hy : Small y) (h : Scaled y a b P Q r e1 e2) :
    3 / 25 * y ^ 2 ≤ ff a b P Q r e1 e2 ∧ y ^ 2 / 8 - y ^ 3 ≤ ff a b P Q r e1 e2 := by
  have a1 := a_lower hy h
  have a2 := a_upper hy h
  have b1 := b_lower hy h
  have b2 := b_upper hy h
  have r1 := r_lower hy h
  have r2 := r_upper hy h
  obtain ⟨c1, c2⟩ := e1_bounds hy h
  obtain ⟨d1, d2⟩ := e2_bounds hy h
  obtain ⟨x1, x2⟩ := XY_bounds hy h
  have ha0 := h.a_pos
  have hb0 := h.b_pos
  rw [ff_eq]
  generalize (Q - r * P) * (2 - e1 - r * (2 + e2)) = Z at x1 x2 ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
  have m1 := mul_le_mul d1 a1 (by linarith) (by linarith)
  have m2 := mul_le_mul c2 b2 hb0.le (by linarith)
  have m3 := mul_le_mul d2 a2 ha0.le (by linarith)
  generalize e2 * a = ea at m1 m3 ⊢
  generalize e1 * b = eb at m2 ⊢
  have m4 := mul_le_mul
    (show 1 - r ≤ 1 - (1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 4) by linarith)
    (show 2 * (b - a) + e1 + e2 - 2 * ea ≤ y + y ^ 2 / 4 by linarith) (by linarith) (by linarith)
  have m5 := mul_le_mul
    (pow_le_pow_left₀ (by linarith)
      (show 1 - (1 - y / 2 + y ^ 2 / 8 - y ^ 3 / 10) ≤ 1 - r by linarith) 2)
    (show 2 + (y / 2 - y ^ 2 / 2) ≤ 2 + (e2 - ea) by linarith)
    (by linarith) (sq_nonneg _)
  generalize (1 - r) * (2 * (b - a) + e1 + e2 - 2 * ea) = Z1 at m4 ⊢
  generalize (1 - r) ^ 2 * (2 + (e2 - ea)) = Z2 at m5 ⊢
  constructor
  · linarith
  · linarith

end bounds

/-! ### From the entries to the scaled quantities -/

theorem gam_scale {a b P Q r : ℝ} (hr : r * (b * Q) = a * P) (x e1 e2 : ℝ) :
    gamAux (x * (1 - b)) x (x * (1 + a)) (x * Q) (x * P) (1 - e1) (1 + e2)
      (x ^ 2 * (b * Q) / 2) (x ^ 2 * (a * P) / 2)
      = x ^ 5 * (b * Q) ^ 2 / 4 * ff a b P Q r e1 e2 := by
  rw [← hr]
  unfold gamAux ff
  ring

theorem c_alg {x a b P Q r : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (hQ : 0 < Q)
    (hr0 : 0 < r) (hr : r * (b * Q) = a * P) (K₁ K₂ F : ℝ) :
    4 * K₁ * K₂ * (x ^ 5 * (b * Q) ^ 2 / 4 * F) ^ 2
      / ((x * Q) ^ 2 * (x * P) ^ 2 * (x * b) ^ 3 * (x * a) ^ 3)
      = K₁ * K₂ * F ^ 2 / (4 * r ^ 2 * a * b) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination
    (K₁ * K₂ * F ^ 2 * x ^ 10 * b ^ 3 * a * Q ^ 2 * (r * (b * Q) + a * P)) * hr

/-- The scaled quantities belonging to `N`, and `c_N(M)^2` in terms of them. -/
theorem scaled_exists (N : ℕ) : ∃ a b P Q r e1 e2 : ℝ,
    Scaled (1 / ((N : ℝ) + 1)) a b P Q r e1 e2 ∧
    ∀ M : ℕ, c M N ^ 2
      = ((N : ℝ) + 1) * ((N : ℝ) + M + 1) * ff a b P Q r e1 e2 ^ 2 / (4 * r ^ 2 * a * b) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hx := v_succ_pos N
  have hx4 := v_succ_pow N
  -- the four quotients
  obtain ⟨a, ha⟩ : ∃ a, v (N + 2) = v (N + 1) * (1 + a) :=
    ⟨v (N + 2) / v (N + 1) - 1, by
      rw [show 1 + (v (N + 2) / v (N + 1) - 1) = v (N + 2) / v (N + 1) by ring,
        mul_div_cancel₀ _ hx.ne']⟩
  obtain ⟨b, hb⟩ : ∃ b, v N = v (N + 1) * (1 - b) :=
    ⟨1 - v N / v (N + 1), by
      rw [show 1 - (1 - v N / v (N + 1)) = v N / v (N + 1) by ring, mul_div_cancel₀ _ hx.ne']⟩
  obtain ⟨P, hP⟩ : ∃ P, w (N + 1) = v (N + 1) * P :=
    ⟨w (N + 1) / v (N + 1), by rw [mul_div_cancel₀ _ hx.ne']⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, w N = v (N + 1) * Q :=
    ⟨w N / v (N + 1), by rw [mul_div_cancel₀ _ hx.ne']⟩
  have hv2 : v (N + 2) ^ 4 = (N : ℝ) + 2 := by
    rw [v_pow]
    norm_num
  have hw1 : w (N + 1) ^ 4 = 4 * (N : ℝ) + 6 := by
    rw [w_pow, cast_succ']
    ring
  have hD0 : Del N = v (N + 1) * b := by rw [Del, hb]; ring
  have hD1 : Del (N + 1) = v (N + 1) * a := by rw [Del_succ, ha]; ring
  have ha0 : 0 < a := by
    have h := Del_pos (N + 1)
    rw [hD1] at h
    exact (mul_pos_iff_of_pos_left hx).1 h
  have hb0 : 0 < b := by
    have h := Del_pos N
    rw [hD0] at h
    exact (mul_pos_iff_of_pos_left hx).1 h
  have hP0 : 0 < P := by
    have h := w_pos (N + 1)
    rw [hP] at h
    exact (mul_pos_iff_of_pos_left hx).1 h
  have hQ0 : 0 < Q := by
    have h := w_pos N
    rw [hQ] at h
    exact (mul_pos_iff_of_pos_left hx).1 h
  have hb1 : b ≤ 1 := by
    have h := v_nonneg N
    rw [hb] at h
    have h2 := (mul_nonneg_iff_of_pos_left hx).1 h
    linarith
  have hyL : 1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) = 1 := one_div_mul_cancel hL.ne'
  have hr : a * P / (b * Q) * (b * Q) = a * P := div_mul_cancel₀ _ (mul_pos hb0 hQ0).ne'
  have hr0 : 0 < a * P / (b * Q) := div_pos (mul_pos ha0 hP0) (mul_pos hb0 hQ0)
  have h21 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have h23 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
  have hf1 : 1 / (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) = 1 := one_div_mul_cancel h21
  have hf2 : 1 / (2 * (N : ℝ) + 3) * (2 * (N : ℝ) + 3) = 1 := one_div_mul_cancel h23
  -- the two rational factors, before the names are fixed
  have hk1 : (2 * ((N : ℝ) + 1) - 2) / (2 * ((N : ℝ) + 1) - 1) = 1 - 1 / (2 * (N : ℝ) + 1) := by
    rw [show 2 * ((N : ℝ) + 1) - 1 = 2 * (N : ℝ) + 1 by ring, div_eq_iff h21]
    linear_combination hf1
  have hk2 : (2 * ((N : ℝ) + 1) + 2) / (2 * ((N : ℝ) + 1) + 1) = 1 + 1 / (2 * (N : ℝ) + 3) := by
    rw [show 2 * ((N : ℝ) + 1) + 1 = 2 * (N : ℝ) + 3 by ring, div_eq_iff h23]
    linear_combination -hf2
  generalize a * P / (b * Q) = r at hr hr0
  generalize 1 / (2 * (N : ℝ) + 1) = e1 at hf1 hk1
  generalize 1 / (2 * (N : ℝ) + 3) = e2 at hf2 hk2
  refine ⟨a, b, P, Q, r, e1, e2, ?_, fun M => ?_⟩
  · generalize 1 / ((N : ℝ) + 1) = y at hyL ⊢
    refine ⟨ha0, hb0, hb1, hP0, hQ0, hr0, ?_, ?_, ?_, ?_, hr, ?_, ?_⟩
    · refine mul_left_cancel₀ hL.ne' ?_
      have h1 : v (N + 1) ^ 4 * (1 + a) ^ 4 = (N : ℝ) + 2 := by rw [← mul_pow, ← ha, hv2]
      rw [hx4] at h1
      linear_combination h1 - hyL
    · refine mul_left_cancel₀ hL.ne' ?_
      have h1 : v (N + 1) ^ 4 * (1 - b) ^ 4 = (N : ℝ) := by rw [← mul_pow, ← hb, v_pow]
      rw [hx4] at h1
      linear_combination h1 + hyL
    · refine mul_left_cancel₀ hL.ne' ?_
      have h1 : v (N + 1) ^ 4 * P ^ 4 = 4 * (N : ℝ) + 6 := by rw [← mul_pow, ← hP, hw1]
      rw [hx4] at h1
      linear_combination h1 - 2 * hyL
    · refine mul_left_cancel₀ hL.ne' ?_
      have h1 : v (N + 1) ^ 4 * Q ^ 4 = 2 * (2 * (N : ℝ) + 1) := by rw [← mul_pow, ← hQ, w_pow]
      rw [hx4] at h1
      linear_combination h1 + 2 * hyL
    · refine mul_left_cancel₀ hL.ne' ?_
      linear_combination hf1 - (e1 + 1) * hyL
    · refine mul_left_cancel₀ hL.ne' ?_
      linear_combination hf2 + (e2 - 1) * hyL
  · have hp0 : p N = v (N + 1) ^ 2 * (b * Q) / 2 := by rw [p, hD0, hQ]; ring
    have hp1 : p (N + 1) = v (N + 1) ^ 2 * (a * P) / 2 := by rw [p, hD1, hP]; ring
    have hg : gam N = v (N + 1) ^ 5 * (b * Q) ^ 2 / 4 * ff a b P Q r e1 e2 := by
      rw [gam, hk1, hk2, hp0, hp1, hQ, hP, ha, hb]
      exact gam_scale hr (v (N + 1)) e1 e2
    rw [c_sq, hg, hD0, hD1, hQ, hP]
    exact c_alg hx ha0 hb0 hP0 hQ0 hr0 hr _ _ _

/-! ### The bound of the tail -/

theorem y_small {N : ℕ} (hN : 64 ≤ N) : Small (1 / ((N : ℝ) + 1)) := by
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  refine small (one_div_pos.2 (by linarith)) (one_div_le_one_div_of_le (by norm_num) (by linarith))

/-- `(N+1)(N+M+1) F^2 ≤ (112/65) (63/500)^2 y^2`. -/
theorem numerator_le {n m y F : ℝ} (hn : 0 < n) (hy0 : 0 < y) (hy1 : y ≤ 1 / 65) (hyn : y * n = 1)
    (hm0 : 0 ≤ m) (hm : m ≤ 47) (hF0 : 0 ≤ F) (hF : F ≤ 63 / 500 * y ^ 2) :
    n * (n + m) * F ^ 2 ≤ 112 / 65 * (63 / 500) ^ 2 * y ^ 2 := by
  have h1 : F * n ≤ 63 / 500 * y := by
    calc F * n ≤ 63 / 500 * y ^ 2 * n := mul_le_mul_of_nonneg_right hF hn.le
      _ = 63 / 500 * y * (y * n) := by ring
      _ = 63 / 500 * y := by rw [hyn, mul_one]
  have h2 : (F * n) ^ 2 ≤ (63 / 500 * y) ^ 2 := pow_le_pow_left₀ (mul_nonneg hF0 hn.le) h1 2
  have h3 : m * y ≤ 47 * (1 / 65) := mul_le_mul hm hy1 hy0.le (by norm_num)
  have h4 : 1 + m * y ≤ 112 / 65 := by linarith
  have h5 := mul_le_mul h4 h2 (sq_nonneg _) (by norm_num)
  calc n * (n + m) * F ^ 2 = (1 + m * y) * (F * n) ^ 2 := by
        linear_combination (-(F ^ 2 * n * m)) * hyn
    _ ≤ 112 / 65 * (63 / 500 * y) ^ 2 := h5
    _ = 112 / 65 * (63 / 500) ^ 2 * y ^ 2 := by ring

/-- **The tail of the Jacobi matrices** (Lemma 6(b) of the paper). -/
theorem c_tail {M N : ℕ} (hN : 64 ≤ N) (hM : M ≤ 47) : 0 < c M N ∧ c M N ≤ 3421 / 10000 := by
  obtain ⟨a, b, P, Q, r, e1, e2, hs, hc⟩ := scaled_exists N
  have hy := y_small hN
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hyL : 1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) = 1 := one_div_mul_cancel hL.ne'
  have hcM := hc M
  have hM' : (M : ℝ) ≤ 47 := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  generalize 1 / ((N : ℝ) + 1) = y at hs hy hyL
  have f1 := (ff_upper hy hs).1
  have f2 := (ff_lower hy hs).1
  have a1 := a_lower hy hs
  have b1 := b_lower hy hs
  have r1 := r_lower hy hs
  have ha0 := hs.a_pos
  have hb0 := hs.b_pos
  have hr0 := hs.r_pos
  generalize ff a b P Q r e1 e2 = F at f1 f2 hcM
  have hy3 := pow_pos hy.h0 3
  have hy4 := pow_pos hy.h0 4
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hy
  have hy2 : 0 < y ^ 2 := pow_pos h0 2
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) f2
  have hden : 0 < 4 * r ^ 2 * a * b := by positivity
  have hpos : 0 < c M N ^ 2 := by
    rw [hcM]
    exact div_pos (by positivity) hden
  refine ⟨lt_of_le_of_ne (c_nonneg M N) fun h => ?_, ?_⟩
  · rw [← h] at hpos
    norm_num at hpos
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [hcM, div_le_iff₀ hden]
    have k1 : ((N : ℝ) + 1) * ((N : ℝ) + M + 1) * F ^ 2 ≤ 112 / 65 * (63 / 500) ^ 2 * y ^ 2 := by
      have k := numerator_le hL h0 h1 hyL hM0 hM' hF0.le f1
      calc ((N : ℝ) + 1) * ((N : ℝ) + M + 1) * F ^ 2
          = ((N : ℝ) + 1) * ((N : ℝ) + 1 + M) * F ^ 2 := by ring
        _ ≤ _ := k
    have k2 : 31 / 125 * y ≤ a := by linarith
    have k3 : 1 / 4 * y ≤ b := by linarith
    have k4 : (129 / 130 : ℝ) ≤ r := by linarith
    have k5 : (129 / 130 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) k4 2
    have k6 : 31 / 125 * y * (1 / 4 * y) ≤ a * b := mul_le_mul k2 k3 (by linarith) ha0.le
    have k7 : (129 / 130 : ℝ) ^ 2 * (31 / 125 * y * (1 / 4 * y)) ≤ r ^ 2 * (a * b) :=
      mul_le_mul k5 k6 (by positivity) (sq_nonneg r)
    calc ((N : ℝ) + 1) * ((N : ℝ) + M + 1) * F ^ 2 ≤ 112 / 65 * (63 / 500) ^ 2 * y ^ 2 := k1
      _ ≤ (3421 / 10000) ^ 2 * (4 * ((129 / 130) ^ 2 * (31 / 125 * y * (1 / 4 * y)))) := by
          have e : (3421 / 10000 : ℝ) ^ 2 * (4 * ((129 / 130) ^ 2 * (31 / 125 * y * (1 / 4 * y))))
              = (3421 / 10000) ^ 2 * (129 / 130) ^ 2 * (31 / 125) * y ^ 2 := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (by norm_num) hy2.le
      _ ≤ (3421 / 10000) ^ 2 * (4 * (r ^ 2 * (a * b))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          linarith
      _ = (3421 / 10000) ^ 2 * (4 * r ^ 2 * a * b) := by ring

/-! ### The limit -/

theorem tendsto_of_close {g y : ℕ → ℝ} {l : ℝ} (hy : Tendsto y atTop (𝓝 0))
    (h : ∀ᶠ N in atTop, l - y N ≤ g N ∧ g N ≤ l + y N) : Tendsto g atTop (𝓝 l) := by
  have h1 : Tendsto (fun N => l - y N) atTop (𝓝 l) := by
    have := (tendsto_const_nhds (x := l)).sub hy
    rwa [sub_zero] at this
  have h2 : Tendsto (fun N => l + y N) atTop (𝓝 l) := by
    have := (tendsto_const_nhds (x := l)).add hy
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (h.mono fun _ k => k.1) (h.mono fun _ k => k.2)

theorem limit_alg {n m y a b r F : ℝ} (hy : 0 < y) (hyn : y * n = 1) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) : n * (n + m) * F ^ 2 / (4 * r ^ 2 * a * b)
      = (1 + m * y) * (F / y ^ 2) ^ 2 / (4 * r ^ 2 * (a / y) * (b / y)) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, F = φ * y ^ 2 := ⟨F / y ^ 2, (div_mul_cancel₀ F (pow_pos hy 2).ne').symm⟩
  obtain ⟨α, rfl⟩ : ∃ α, a = α * y := ⟨a / y, (div_mul_cancel₀ a hy.ne').symm⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = β * y := ⟨b / y, (div_mul_cancel₀ b hy.ne').symm⟩
  have hα : 0 < α := (mul_pos_iff_of_pos_right hy).1 ha
  have hβ : 0 < β := (mul_pos_iff_of_pos_right hy).1 hb
  rw [mul_div_cancel_right₀ φ (pow_pos hy 2).ne', mul_div_cancel_right₀ α hy.ne',
    mul_div_cancel_right₀ β hy.ne', div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (4 * φ ^ 2 * r ^ 2 * α * β * y ^ 2 * (y * n + 1 + m * y)) * hyn

/-- For fixed `M` the entries `c_N(M)` tend to `1/4` (Lemma 6(b) of the paper). -/
theorem c_tendsto (M : ℕ) : Tendsto (fun N => c M N) atTop (𝓝 (1 / 4)) := by
  choose a b P Q r e1 e2 hs hc using scaled_exists
  have hy0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ᶠ N : ℕ in atTop, Small (1 / ((N : ℝ) + 1)) :=
    eventually_atTop.2 ⟨64, fun N hN => y_small hN⟩
  have la : Tendsto (fun N => a N / (1 / ((N : ℝ) + 1))) atTop (𝓝 (1 / 4)) := by
    refine tendsto_of_close hy0 (hev.mono fun N hy => ?_)
    have k1 := a_lower hy (hs N)
    have k2 := a_upper hy (hs N)
    generalize 1 / ((N : ℝ) + 1) = y at hy k1 k2 ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
    rw [le_div_iff₀ h0, div_le_iff₀ h0]
    constructor
    · linarith
    · linarith
  have lb : Tendsto (fun N => b N / (1 / ((N : ℝ) + 1))) atTop (𝓝 (1 / 4)) := by
    refine tendsto_of_close hy0 (hev.mono fun N hy => ?_)
    have k1 := b_lower hy (hs N)
    have k2 := b_upper hy (hs N)
    generalize 1 / ((N : ℝ) + 1) = y at hy k1 k2 ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
    rw [le_div_iff₀ h0, div_le_iff₀ h0]
    constructor
    · linarith
    · linarith
  have lr : Tendsto r atTop (𝓝 1) := by
    refine tendsto_of_close hy0 (hev.mono fun N hy => ?_)
    have k1 := r_lower hy (hs N)
    have k2 := r_upper hy (hs N)
    generalize 1 / ((N : ℝ) + 1) = y at hy k1 k2 ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hy
    constructor
    · linarith
    · linarith
  have lf : Tendsto (fun N => ff (a N) (b N) (P N) (Q N) (r N) (e1 N) (e2 N)
      / (1 / ((N : ℝ) + 1)) ^ 2) atTop (𝓝 (1 / 8)) := by
    refine tendsto_of_close hy0 (hev.mono fun N hy => ?_)
    have k1 := (ff_lower hy (hs N)).2
    have k2 := (ff_upper hy (hs N)).2
    generalize 1 / ((N : ℝ) + 1) = y at hy k1 k2 ⊢
    have h2 : 0 < y ^ 2 := pow_pos hy.h0 2
    rw [le_div_iff₀ h2, div_le_iff₀ h2]
    constructor
    · linarith
    · linarith
  have lM : Tendsto (fun N : ℕ => 1 + (M : ℝ) * (1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (M : ℝ))).mul hy0)
    rwa [mul_zero, add_zero] at this
  have lsq : Tendsto (fun N => c M N ^ 2) atTop (𝓝 ((1 / 4) ^ 2)) := by
    have k := (lM.mul (lf.pow 2)).div
      (((tendsto_const_nhds (x := (4 : ℝ))).mul (lr.pow 2)).mul la |>.mul lb)
      (by norm_num : (4 : ℝ) * 1 ^ 2 * (1 / 4) * (1 / 4) ≠ 0)
    have e : (1 : ℝ) * (1 / 8) ^ 2 / (4 * 1 ^ 2 * (1 / 4) * (1 / 4)) = (1 / 4) ^ 2 := by norm_num
    rw [e] at k
    refine k.congr fun N => ?_
    have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [hc N M]
    have k3 := limit_alg (m := (M : ℝ)) (F := ff (a N) (b N) (P N) (Q N) (r N) (e1 N) (e2 N))
      (one_div_pos.2 hL) (one_div_mul_cancel hL.ne') (hs N).a_pos (hs N).b_pos (hs N).r_pos
    rw [show (N : ℝ) + 1 + M = (N : ℝ) + M + 1 by ring] at k3
    exact k3.symm
  have k := (Real.continuous_sqrt.tendsto _).comp lsq
  rw [Real.sqrt_sq (by norm_num)] at k
  exact k.congr fun N => Real.sqrt_sq (c_nonneg M N)

end TU
