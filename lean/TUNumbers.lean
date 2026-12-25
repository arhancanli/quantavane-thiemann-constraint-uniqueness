import Mathlib
/-! The numbers of the leading part of the operator, with the formulas of the paper.

`v N = N^(1/4)`, `Del N = v (N+1) - v N`, `w N = (2(2N+1))^(1/4)`, `p N = Del N * w N / 2`; `beta N`, `d N`, `o N` and the
entries `c N M` of the Jacobi matrix `C_M`. In `u₁ … s₋` the paper writes `L = N + 1`. -/
namespace TU

noncomputable def v (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
noncomputable def Del (N : ℕ) : ℝ := v (N + 1) - v N
noncomputable def w (N : ℕ) : ℝ := (2 * (2 * (N : ℝ) + 1)) ^ (1 / 4 : ℝ)
noncomputable def p (N : ℕ) : ℝ := 1 / 2 * Del N * w N

noncomputable def u₁ (N : ℕ) : ℝ := √((N : ℝ) + 1) * p N
noncomputable def u₂ (N : ℕ) : ℝ := √((N : ℝ) + 1) * p (N + 1)
noncomputable def e₁ (N : ℕ) : ℝ := (2 * ((N : ℝ) + 1) - 2) / (2 * ((N : ℝ) + 1) - 1) * u₁ N
noncomputable def e₂ (N : ℕ) : ℝ := (2 * ((N : ℝ) + 1) + 2) / (2 * ((N : ℝ) + 1) + 1) * u₂ N
noncomputable def sp (N : ℕ) : ℝ :=
  -Del (N + 1) * (u₁ N + e₂ N) + (w (N + 1) - v (N + 2)) * (u₁ N - u₂ N)
    + (w (N + 1) - v (N + 1)) * (e₁ N - e₂ N)
noncomputable def sm (N : ℕ) : ℝ :=
  -Del N * (u₂ N + e₁ N) + (w N - v N) * (u₁ N - u₂ N) + (w N - v (N + 1)) * (e₁ N - e₂ N)

/-- `√L β_N = u₂ s₊ - u₁ s₋`. -/
noncomputable def beta (N : ℕ) : ℝ := (u₂ N * sp N - u₁ N * sm N) / √((N : ℝ) + 1)

/-- `d_N = 2^(1/4) (2N+1)^(1/2) ((N+1)^(1/4) - N^(1/4))^3`. -/
noncomputable def d (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * (N : ℝ) + 1) ^ (1 / 2 : ℝ)
    * (((N : ℝ) + 1) ^ (1 / 4 : ℝ) - (N : ℝ) ^ (1 / 4 : ℝ)) ^ 3

/-- `o_N = 2^(3/4) |β_N|`. -/
noncomputable def o (N : ℕ) : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) * |beta N|

/-- The off-diagonal entries `c_N(M) = o_N (N+M+1)^(1/2) / (d_N d_{N+1})^(1/2)` of the Jacobi matrix `C_M`. -/
noncomputable def c (M N : ℕ) : ℝ :=
  o N * ((N : ℝ) + M + 1) ^ (1 / 2 : ℝ) / (d N * d (N + 1)) ^ (1 / 2 : ℝ)

/-! ### Fourth roots -/

theorem quarter_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem v_nonneg (N : ℕ) : 0 ≤ v N := Real.rpow_nonneg (Nat.cast_nonneg N) _
theorem v_pow (N : ℕ) : v N ^ 4 = N := quarter_pow (Nat.cast_nonneg N)
theorem w_pos (N : ℕ) : 0 < w N := Real.rpow_pos_of_pos (by positivity) _
theorem w_pow (N : ℕ) : w N ^ 4 = 2 * (2 * (N : ℝ) + 1) := quarter_pow (by positivity)

theorem v_succ_pow (N : ℕ) : v (N + 1) ^ 4 = (N : ℝ) + 1 := by rw [v_pow]; push_cast; ring

theorem v_succ_pos (N : ℕ) : 0 < v (N + 1) :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos N) _

theorem v_lt (N : ℕ) : v N < v (N + 1) := by
  refine lt_of_pow_lt_pow_left₀ 4 (v_succ_pos N).le ?_
  rw [v_pow, v_succ_pow]
  linarith

theorem Del_pos (N : ℕ) : 0 < Del N := sub_pos.2 (v_lt N)

/-- `((N+1)^(1/4) - N^(1/4)) ((N+1)^(3/4) + … + N^(3/4)) = 1`. -/
theorem Del_mul (N : ℕ) :
    Del N * (v (N + 1) ^ 3 + v (N + 1) ^ 2 * v N + v (N + 1) * v N ^ 2 + v N ^ 3) = 1 := by
  have h1 := v_succ_pow N
  have h2 := v_pow N
  rw [Del]
  linear_combination h1 - h2

theorem one_le_Del (N : ℕ) : 1 ≤ Del N * (4 * v (N + 1) ^ 3) := by
  have h0 := v_nonneg N
  have h1 := (v_lt N).le
  have h3 : v N ^ 3 ≤ v (N + 1) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : v (N + 1) ^ 2 * v N ≤ v (N + 1) ^ 2 * v (N + 1) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h5 : v (N + 1) * v N ^ 2 ≤ v (N + 1) * v (N + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (v_succ_pos N).le
  rw [← Del_mul N]
  refine mul_le_mul_of_nonneg_left ?_ (Del_pos N).le
  have h6 : v (N + 1) ^ 2 * v (N + 1) = v (N + 1) ^ 3 := by ring
  have h7 : v (N + 1) * v (N + 1) ^ 2 = v (N + 1) ^ 3 := by ring
  linarith

theorem Del_le_one (N : ℕ) : Del N * (4 * v N ^ 3) ≤ 1 := by
  have h0 := v_nonneg N
  have h1 := (v_lt N).le
  have h3 : v N ^ 3 ≤ v (N + 1) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : v N ^ 2 * v N ≤ v (N + 1) ^ 2 * v N :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) h0
  have h5 : v N * v N ^ 2 ≤ v (N + 1) * v N ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  rw [← Del_mul N]
  refine mul_le_mul_of_nonneg_left ?_ (Del_pos N).le
  have h6 : v N ^ 2 * v N = v N ^ 3 := by ring
  have h7 : v N * v N ^ 2 = v N ^ 3 := by ring
  linarith

/-! ### The numbers `d_N` -/

noncomputable def t : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)

theorem t_pos : 0 < t := Real.rpow_pos_of_pos two_pos _
theorem t_pow : t ^ 4 = 2 := quarter_pow zero_le_two
theorem t_cube : (2 : ℝ) ^ (3 / 4 : ℝ) = t ^ 3 := by
  rw [t, ← Real.rpow_mul_natCast zero_le_two]
  norm_num

theorem d_eq (N : ℕ) : d N = t * √(2 * (N : ℝ) + 1) * Del N ^ 3 := by
  rw [d, t, Del, v, v, Real.sqrt_eq_rpow]
  push_cast
  rfl

theorem d_pos (N : ℕ) : 0 < d N := by
  rw [d_eq]
  have h1 : 0 < √(2 * (N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  exact mul_pos (mul_pos t_pos h1) (pow_pos (Del_pos N) 3)

theorem sqrt_succ (N : ℕ) : √((N : ℝ) + 1) = v (N + 1) ^ 2 := by
  rw [← v_succ_pow N, show v (N + 1) ^ 4 = (v (N + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

theorem rpow_neg_seven {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(7 / 4) : ℝ) = ((x ^ (1 / 4 : ℝ)) ^ 7)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.rpow_mul_natCast hx]
  norm_num

/-- **Lower bound**: `d_N ≥ (2^(1/4)/64) (N+1)^(-7/4)` for all `N ≥ 0`. -/
theorem d_lower (N : ℕ) :
    (2 : ℝ) ^ (1 / 4 : ℝ) / 64 * ((N : ℝ) + 1) ^ (-(7 / 4) : ℝ) ≤ d N := by
  have hb := v_succ_pos N
  have e1 : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) = v (N + 1) := by rw [v]; push_cast; rfl
  rw [rpow_neg_seven (by positivity), e1, d_eq]
  have h1 : v (N + 1) ^ 2 ≤ √(2 * (N : ℝ) + 1) := by
    rw [← sqrt_succ]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h2 : (4 * v (N + 1) ^ 3)⁻¹ ≤ Del N := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact one_le_Del N
  have h3 : ((4 * v (N + 1) ^ 3)⁻¹) ^ 3 ≤ Del N ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have h4 : v (N + 1) ^ 2 * ((4 * v (N + 1) ^ 3)⁻¹) ^ 3 ≤ √(2 * (N : ℝ) + 1) * Del N ^ 3 :=
    mul_le_mul h1 h3 (by positivity) (Real.sqrt_nonneg _)
  have h5 : v (N + 1) ^ 2 * ((4 * v (N + 1) ^ 3)⁻¹) ^ 3 = 1 / 64 * (v (N + 1) ^ 7)⁻¹ := by
    field_simp
    norm_num
  calc (2 : ℝ) ^ (1 / 4 : ℝ) / 64 * (v (N + 1) ^ 7)⁻¹
      = t * (1 / 64 * (v (N + 1) ^ 7)⁻¹) := by rw [t]; ring
    _ ≤ t * (√(2 * (N : ℝ) + 1) * Del N ^ 3) :=
        mul_le_mul_of_nonneg_left (h5 ▸ h4) t_pos.le
    _ = t * √(2 * (N : ℝ) + 1) * Del N ^ 3 := by ring

/-- **Upper bound**: `d_N ≤ C N^(-7/4)` for `N ≥ 1`, with `C = 3^(1/2) 2^(1/4)/64`. -/
theorem d_upper {N : ℕ} (hN : 1 ≤ N) :
    d N ≤ √3 * (2 : ℝ) ^ (1 / 4 : ℝ) / 64 * (N : ℝ) ^ (-(7 / 4) : ℝ) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < v N := Real.rpow_pos_of_pos (by linarith) _
  have e1 : (N : ℝ) ^ (1 / 4 : ℝ) = v N := rfl
  rw [rpow_neg_seven (by linarith), e1, d_eq]
  have h1 : √(2 * (N : ℝ) + 1) ≤ √3 * v N ^ 2 := by
    have h2 : √3 * v N ^ 2 = √(3 * (N : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), ← v_pow N, show v N ^ 4 = (v N ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rw [h2]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Del N ≤ (4 * v N ^ 3)⁻¹ := by
    rw [le_inv_comm₀ (Del_pos N) (by positivity), ← one_div, le_div_iff₀ (Del_pos N), mul_comm]
    exact Del_le_one N
  have h3 : Del N ^ 3 ≤ ((4 * v N ^ 3)⁻¹) ^ 3 := pow_le_pow_left₀ (Del_pos N).le h2 3
  have h4 : √(2 * (N : ℝ) + 1) * Del N ^ 3 ≤ √3 * v N ^ 2 * ((4 * v N ^ 3)⁻¹) ^ 3 :=
    mul_le_mul h1 h3 (pow_nonneg (Del_pos N).le 3) (by positivity)
  have h5 : √3 * v N ^ 2 * ((4 * v N ^ 3)⁻¹) ^ 3 = √3 / 64 * (v N ^ 7)⁻¹ := by
    field_simp
    norm_num
  calc t * √(2 * (N : ℝ) + 1) * Del N ^ 3 = t * (√(2 * (N : ℝ) + 1) * Del N ^ 3) := by ring
    _ ≤ t * (√3 / 64 * (v N ^ 7)⁻¹) := mul_le_mul_of_nonneg_left (h5 ▸ h4) t_pos.le
    _ = √3 * (2 : ℝ) ^ (1 / 4 : ℝ) / 64 * (v N ^ 7)⁻¹ := by rw [t]; ring

/-! ### `c_N(M)^2` in terms of fourth roots only -/

/-- The numerator, with free arguments: `v₀, v₁, v₂` stand for `v N, v (N+1), v (N+2)`, `w₀, w₁` for `w N, w (N+1)`,
`k₁, k₂` for `(2L-2)/(2L-1)`, `(2L+2)/(2L+1)`, `p₀, p₁` for `p N, p (N+1)`. -/
def gamAux (v₀ v₁ v₂ w₀ w₁ k₁ k₂ p₀ p₁ : ℝ) : ℝ :=
  p₁ * (-(v₂ - v₁) * (p₀ + k₂ * p₁) + (w₁ - v₂) * (p₀ - p₁) + (w₁ - v₁) * (k₁ * p₀ - k₂ * p₁))
    - p₀ * (-(v₁ - v₀) * (p₁ + k₁ * p₀) + (w₀ - v₀) * (p₀ - p₁) + (w₀ - v₁) * (k₁ * p₀ - k₂ * p₁))

noncomputable def gam (N : ℕ) : ℝ :=
  gamAux (v N) (v (N + 1)) (v (N + 2)) (w N) (w (N + 1))
    ((2 * ((N : ℝ) + 1) - 2) / (2 * ((N : ℝ) + 1) - 1))
    ((2 * ((N : ℝ) + 1) + 2) / (2 * ((N : ℝ) + 1) + 1)) (p N) (p (N + 1))

theorem beta_eq (N : ℕ) : beta N = √((N : ℝ) + 1) * gam N := by
  have h : √((N : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [beta, div_eq_iff h, gam, gamAux, sp, sm, e₁, e₂, u₁, u₂, Del, Del]
  ring

theorem sqrt_w (N : ℕ) : w N ^ 2 = √2 * √(2 * (N : ℝ) + 1) := by
  rw [← Real.sqrt_mul zero_le_two, ← w_pow, show w N ^ 4 = (w N ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

theorem c_nonneg (M N : ℕ) : 0 ≤ c M N := by
  rw [c, o]
  have := (mul_pos (d_pos N) (d_pos (N + 1))).le
  positivity

/-- `c_N(M)^2` as a rational function of fourth roots. -/
theorem c_sq (M N : ℕ) :
    c M N ^ 2 = 4 * ((N : ℝ) + 1) * ((N : ℝ) + M + 1) * gam N ^ 2
      / (w N ^ 2 * w (N + 1) ^ 2 * Del N ^ 3 * Del (N + 1) ^ 3) := by
  have hd := mul_pos (d_pos N) (d_pos (N + 1))
  have hD0 := Del_pos N
  have hD1 := Del_pos (N + 1)
  have ht := t_pos
  have h1 : 0 < √(2 * (N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(2 * ((N + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h3 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h4 : √((N : ℝ) + 1) * √((N : ℝ) + 1) = (N : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  have e1 : ((d N * d (N + 1)) ^ (1 / 2 : ℝ)) ^ 2 = d N * d (N + 1) := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hd.le]
  have e2 : (((N : ℝ) + M + 1) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) + M + 1 := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have e3 : o N ^ 2 = 2 * t ^ 2 * (((N : ℝ) + 1) * gam N ^ 2) := by
    rw [o, t_cube, mul_pow, sq_abs, beta_eq]
    linear_combination (t ^ 2 * (√((N : ℝ) + 1) * gam N) ^ 2) * t_pow
      + (2 * t ^ 2 * gam N ^ 2) * h4
  have e4 : w N ^ 2 * w (N + 1) ^ 2
      = 2 * (√(2 * (N : ℝ) + 1) * √(2 * ((N + 1 : ℕ) : ℝ) + 1)) := by
    rw [sqrt_w, sqrt_w]
    linear_combination (√(2 * (N : ℝ) + 1) * √(2 * ((N + 1 : ℕ) : ℝ) + 1)) * h3
  rw [c, div_pow, mul_pow, e1, e2, e3, d_eq, d_eq, e4]
  field_simp
  ring

end TU
