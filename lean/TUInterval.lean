import TUNumbers
/-! Intervals with natural end points, and enclosures of the numbers `c_N(M)^2` for `N < 64`.

A pair `(a, b)` stands for the real numbers `x` with `a ≤ x S ≤ b`, `S = 10^40`. All quantities are `≥ 0`; the one
difference of unknown sign enters through its absolute value. The tables (fourth roots, quotients) are computed when the file is
compiled and written into it as numbers; nothing is assumed about them: every inequality is evaluated by the
kernel (`decide +kernel`, natural numbers only). -/
namespace TU

/-- The scale `10^40`. -/
def S : ℕ := 10000000000000000000000000000000000000000

theorem S_pos_nat : 0 < S := by norm_num [S]
theorem S_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 S_pos_nat

abbrev Iv := ℕ × ℕ

/-- `x` lies in the interval. -/
def Mem (x : ℝ) (I : Iv) : Prop := (I.1 : ℝ) ≤ x * S ∧ x * S ≤ (I.2 : ℝ)

def addI (I J : Iv) : Iv := (I.1 + J.1, I.2 + J.2)
def mulI (I J : Iv) : Iv := (I.1 * J.1 / S, I.2 * J.2 / S + 1)
/-- the absolute value of the difference -/
def absI (I J : Iv) : Iv := (I.1 - J.2 + (J.1 - I.2), I.2 - J.1 + (J.2 - I.1))
/-- the product with the fraction `n / m` -/
def ratI (n m : ℕ) (I : Iv) : Iv := (n * I.1 / m, n * I.2 / m + 1)
def natI (n : ℕ) (I : Iv) : Iv := (n * I.1, n * I.2)

theorem div_lb (m n : ℕ) : ((m / n : ℕ) : ℝ) * n ≤ m := by
  exact_mod_cast Nat.div_mul_le_self m n

theorem div_ub (m : ℕ) {n : ℕ} (hn : 0 < n) : (m : ℝ) ≤ ((m / n + 1 : ℕ) : ℝ) * n := by
  have h : m ≤ (m / n + 1) * n := by
    have h1 := Nat.div_add_mod m n
    have h2 := Nat.mod_lt m hn
    calc m = n * (m / n) + m % n := h1.symm
      _ ≤ n * (m / n) + n := Nat.add_le_add_left h2.le _
      _ = (m / n + 1) * n := by ring
  exact_mod_cast h

theorem cast_sub_ge (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  rcases le_total n m with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have h1 : (m : ℝ) ≤ n := Nat.cast_le.2 h
    linarith

theorem mem_nonneg {x : ℝ} {I : Iv} (h : Mem x I) : 0 ≤ x := by
  by_contra hx
  have h1 := mul_neg_of_neg_of_pos (not_le.1 hx) S_pos
  have h2 : (0 : ℝ) ≤ (I.1 : ℝ) := Nat.cast_nonneg _
  exact absurd (h2.trans h.1) (not_le.2 h1)

theorem mem_add {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) : Mem (x + y) (addI I J) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor
  · show ((I.1 + J.1 : ℕ) : ℝ) ≤ (x + y) * S
    rw [Nat.cast_add]
    linarith
  · show (x + y) * S ≤ ((I.2 + J.2 : ℕ) : ℝ)
    rw [Nat.cast_add]
    linarith

theorem mem_natI (n : ℕ) {x : ℝ} {I : Iv} (hx : Mem x I) : Mem (n * x) (natI n I) := by
  obtain ⟨h1, h2⟩ := hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · show ((n * I.1 : ℕ) : ℝ) ≤ n * x * S
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hn
  · show n * x * S ≤ ((n * I.2 : ℕ) : ℝ)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hn

theorem mem_ratI {n m : ℕ} (hm : 0 < m) {x : ℝ} {I : Iv} (hx : Mem x I) :
    Mem (x * ((n : ℝ) / m)) (ratI n m I) := by
  obtain ⟨h1, h2⟩ := hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have e : x * ((n : ℝ) / m) * S * m = n * (x * S) := by
    have e1 : (n : ℝ) / m * m = n := div_mul_cancel₀ _ hm'.ne'
    linear_combination x * S * e1
  constructor
  · show ((n * I.1 / m : ℕ) : ℝ) ≤ x * ((n : ℝ) / m) * S
    refine le_of_mul_le_mul_right ?_ hm'
    rw [e]
    refine (div_lb (n * I.1) m).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h1 hn
  · show x * ((n : ℝ) / m) * S ≤ ((n * I.2 / m + 1 : ℕ) : ℝ)
    refine le_of_mul_le_mul_right ?_ hm'
    rw [e]
    refine le_trans ?_ (div_ub (n * I.2) hm)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h2 hn

theorem mem_mul {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) : Mem (x * y) (mulI I J) := by
  have hS := S_pos
  have hx0 := mul_nonneg (mem_nonneg hx) hS.le
  have hy0 := mul_nonneg (mem_nonneg hy) hS.le
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor
  · show ((I.1 * J.1 / S : ℕ) : ℝ) ≤ x * y * S
    refine le_of_mul_le_mul_right ?_ hS
    refine (div_lb (I.1 * J.1) S).trans ?_
    rw [Nat.cast_mul]
    calc (I.1 : ℝ) * J.1 ≤ x * S * (y * S) := mul_le_mul h1 h3 (Nat.cast_nonneg _) hx0
      _ = x * y * S * S := by ring
  · show x * y * S ≤ ((I.2 * J.2 / S + 1 : ℕ) : ℝ)
    refine le_of_mul_le_mul_right ?_ hS
    refine le_trans ?_ (div_ub (I.2 * J.2) S_pos_nat)
    rw [Nat.cast_mul]
    calc x * y * S * S = x * S * (y * S) := by ring
      _ ≤ (I.2 : ℝ) * J.2 := mul_le_mul h2 h4 hy0 (Nat.cast_nonneg _)

theorem mem_abs {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) : Mem |x - y| (absI I J) := by
  have hS := S_pos
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have e : |x - y| * S = |x * S - y * S| := by
    rw [← sub_mul, abs_mul, abs_of_pos hS]
  constructor
  · show ((I.1 - J.2 + (J.1 - I.2) : ℕ) : ℝ) ≤ |x - y| * S
    rw [e, Nat.cast_add]
    rcases le_total I.1 J.2 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add]
      rcases le_total J.1 I.2 with k | k
      · rw [Nat.sub_eq_zero_of_le k, Nat.cast_zero]
        exact abs_nonneg _
      · rw [Nat.cast_sub k, abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
    · have k : J.1 ≤ I.2 := by
        have k1 : (J.1 : ℝ) ≤ J.2 := h3.trans h4
        have k2 : (J.2 : ℝ) ≤ I.1 := Nat.cast_le.2 h
        have k3 : (J.1 : ℝ) ≤ I.2 := (k1.trans k2).trans (h1.trans h2)
        exact Nat.cast_le.1 k3
      rw [Nat.sub_eq_zero_of_le k, Nat.cast_zero, add_zero, Nat.cast_sub h]
      exact le_trans (by linarith) (le_abs_self _)
  · show |x - y| * S ≤ ((I.2 - J.1 + (J.2 - I.1) : ℕ) : ℝ)
    rw [e, Nat.cast_add]
    have k1 := cast_sub_ge I.2 J.1
    have k2 := cast_sub_ge J.2 I.1
    have k3 : (0 : ℝ) ≤ ((I.2 - J.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have k4 : (0 : ℝ) ≤ ((J.2 - I.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem mem_sub {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) (h : y ≤ x) :
    Mem (x - y) (absI I J) := by
  have h1 := mem_abs hx hy
  rwa [abs_of_nonneg (sub_nonneg.2 h)] at h1

/-- A quotient, tested without division. -/
def okQ (n d t : Iv) : Bool :=
  decide (t.1 * d.2 ≤ n.1 * S) && (decide (n.2 * S ≤ t.2 * d.1) && decide (0 < t.1))

theorem okQ_mem {x y : ℝ} {n d t : Iv} (h : okQ n d t = true) (hx : Mem x n) (hy : Mem y d)
    (hy0 : 0 < y) : Mem (x / y) t ∧ 0 < t.1 := by
  unfold okQ at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hS := S_pos
  have k1 : (t.1 : ℝ) * d.2 ≤ n.1 * S := by exact_mod_cast h1
  have k2 : (n.2 : ℝ) * S ≤ t.2 * d.1 := by exact_mod_cast h2
  have e : x / y * S * y = x * S := by
    have e1 : x / y * y = x := div_mul_cancel₀ _ hy0.ne'
    linear_combination (S : ℝ) * e1
  refine ⟨⟨?_, ?_⟩, h3⟩
  · refine le_of_mul_le_mul_right ?_ hy0
    rw [e]
    refine le_of_mul_le_mul_right ?_ hS
    calc (t.1 : ℝ) * y * S = t.1 * (y * S) := by ring
      _ ≤ t.1 * d.2 := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)
      _ ≤ n.1 * S := k1
      _ ≤ x * S * S := mul_le_mul_of_nonneg_right hx.1 hS.le
  · refine le_of_mul_le_mul_right ?_ hy0
    rw [e]
    refine le_of_mul_le_mul_right ?_ hS
    calc x * S * S ≤ n.2 * S := mul_le_mul_of_nonneg_right hx.2 hS.le
      _ ≤ t.2 * d.1 := k2
      _ ≤ t.2 * (y * S) := mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg _)
      _ = t.2 * y * S := by ring

/-! ### Fourth roots -/

/-- `r ≤ k^(1/4) S ≤ r + 1`. -/
def okR (k r : ℕ) : Bool :=
  decide (r * r * r * r ≤ k * (S * S * S * S))
    && decide (k * (S * S * S * S) ≤ (r + 1) * (r + 1) * (r + 1) * (r + 1))

theorem root_mem {x : ℝ} {k r : ℕ} (hx : 0 ≤ x) (hk : x ^ 4 = k) (h : okR k r = true) :
    Mem x (r, r + 1) := by
  unfold okR at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have hS := S_pos
  have h1 : (r : ℝ) * r * r * r ≤ k * (S * S * S * S) := by exact_mod_cast h.1
  have h2 : (k : ℝ) * (S * S * S * S) ≤ (r + 1) * (r + 1) * (r + 1) * (r + 1) := by
    exact_mod_cast h.2
  have hxS : 0 ≤ x * S := mul_nonneg hx hS.le
  have e : (x * S) ^ 4 = k * (S * S * S * S) := by rw [← hk]; ring
  constructor
  · show (r : ℝ) ≤ x * S
    refine le_of_pow_le_pow_left₀ four_ne_zero hxS ?_
    rw [e]
    calc (r : ℝ) ^ 4 = r * r * r * r := by ring
      _ ≤ _ := h1
  · show x * S ≤ ((r + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    rw [e]
    calc (k : ℝ) * (S * S * S * S) ≤ (r + 1) * (r + 1) * (r + 1) * (r + 1) := h2
      _ = ((r : ℝ) + 1) ^ 4 := by ring

/-- Table of the fourth roots of `0 … 65`, times `S`, rounded down. -/
def vTab : List ℕ := eval% ((List.range 66).map fun n => Nat.sqrt (Nat.sqrt (n * (S * S * S * S))))

/-- Table of the fourth roots of `2 (2n+1)`, `n = 0 … 64`, times `S`, rounded down. -/
def wTab : List ℕ :=
  eval% ((List.range 65).map fun n => Nat.sqrt (Nat.sqrt (2 * (2 * n + 1) * (S * S * S * S))))

theorem okV : ((List.range 66).all fun n => okR n (vTab.getD n 0)) = true := by decide +kernel
theorem okW : ((List.range 65).all fun n => okR (2 * (2 * n + 1)) (wTab.getD n 0)) = true := by
  decide +kernel

def vI (n : ℕ) : Iv := (vTab.getD n 0, vTab.getD n 0 + 1)
def wI (n : ℕ) : Iv := (wTab.getD n 0, wTab.getD n 0 + 1)

theorem v_mem {n : ℕ} (h : n < 66) : Mem (v n) (vI n) :=
  root_mem (v_nonneg n) (v_pow n) (List.all_eq_true.1 okV n (List.mem_range.2 h))

theorem w_mem {n : ℕ} (h : n < 65) : Mem (w n) (wI n) := by
  have h1 : w n ^ 4 = ((2 * (2 * n + 1) : ℕ) : ℝ) := by
    rw [w_pow]
    norm_num
  exact root_mem (w_pos n).le h1 (List.all_eq_true.1 okW n (List.mem_range.2 h))

/-! ### The entries -/

/-- Positive terms of `4 gam`; `x₁ = w₁-v₂`, `x₂ = w₁-v₁`, `y₀ = w₀-v₀`, `y₁ = w₀-v₁`, `q₀ = k₁ p₀`, `q₁ = k₂ p₁`. -/
def posI (p₀ p₁ q₀ q₁ x₁ x₂ y₀ y₁ d₀ : Iv) : Iv :=
  addI (mulI p₁ (addI (mulI x₁ p₀) (mulI x₂ q₀)))
    (mulI p₀ (addI (addI (mulI d₀ (addI p₁ q₀)) (mulI y₀ p₁)) (mulI y₁ q₁)))
/-- Negative terms. -/
def negI (p₀ p₁ q₀ q₁ x₁ x₂ y₀ y₁ d₁ : Iv) : Iv :=
  addI (mulI p₁ (addI (addI (mulI d₁ (addI p₀ q₁)) (mulI x₁ p₁)) (mulI x₂ q₁)))
    (mulI p₀ (addI (mulI y₀ p₀) (mulI y₁ q₀)))

def numR (n g : ℝ) : ℝ := n * (g * g)
def numI (n : ℕ) (g : Iv) : Iv := natI n (mulI g g)
def denR (w₀ w₁ d₀ d₁ : ℝ) : ℝ :=
  ((4 : ℕ) : ℝ) * (w₀ * w₀ * (w₁ * w₁) * (d₀ * (d₀ * d₀) * (d₁ * (d₁ * d₁))))
def denI (w₀ w₁ d₀ d₁ : Iv) : Iv :=
  natI 4 (mulI (mulI (mulI w₀ w₀) (mulI w₁ w₁))
    (mulI (mulI d₀ (mulI d₀ d₀)) (mulI d₁ (mulI d₁ d₁))))

/-- `|4 gam N|`, first with the differences, then with `p` and `q`. -/
def gamI2 (N : ℕ) (p₀ p₁ x₁ x₂ y₀ y₁ d₀ d₁ : Iv) : Iv :=
  absI (posI p₀ p₁ (ratI (2 * N) (2 * N + 1) p₀) (ratI (2 * N + 4) (2 * N + 3) p₁) x₁ x₂ y₀ y₁ d₀)
    (negI p₀ p₁ (ratI (2 * N) (2 * N + 1) p₀) (ratI (2 * N + 4) (2 * N + 3) p₁) x₁ x₂ y₀ y₁ d₁)
def gamI (N : ℕ) (v₀ v₁ v₂ w₀ w₁ : Iv) : Iv :=
  gamI2 N (mulI (absI v₁ v₀) w₀) (mulI (absI v₂ v₁) w₁) (absI w₁ v₂) (absI w₁ v₁) (absI w₀ v₀)
    (absI w₀ v₁) (absI v₁ v₀) (absI v₂ v₁)

def gI (N : ℕ) : Iv := gamI N (vI N) (vI (N + 1)) (vI (N + 2)) (wI N) (wI (N + 1))
def dI (N : ℕ) : Iv :=
  denI (wI N) (wI (N + 1)) (absI (vI (N + 1)) (vI N)) (absI (vI (N + 2)) (vI (N + 1)))

theorem v_le_w (n k : ℕ) (h : k ≤ 4 * n + 2) : v k ≤ w n := by
  refine le_of_pow_le_pow_left₀ four_ne_zero (w_pos n).le ?_
  rw [v_pow, w_pow]
  have h1 : (k : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at h1
  linarith

theorem factor₁ (N : ℕ) : (2 * ((N : ℝ) + 1) - 2) / (2 * ((N : ℝ) + 1) - 1)
    = ((2 * N : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
  have h1 : 2 * ((N : ℝ) + 1) - 2 = ((2 * N : ℕ) : ℝ) := by push_cast; ring
  have h2 : 2 * ((N : ℝ) + 1) - 1 = ((2 * N + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2]

theorem factor₂ (N : ℕ) : (2 * ((N : ℝ) + 1) + 2) / (2 * ((N : ℝ) + 1) + 1)
    = ((2 * N + 4 : ℕ) : ℝ) / ((2 * N + 3 : ℕ) : ℝ) := by
  have h1 : 2 * ((N : ℝ) + 1) + 2 = ((2 * N + 4 : ℕ) : ℝ) := by push_cast; ring
  have h2 : 2 * ((N : ℝ) + 1) + 1 = ((2 * N + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2]

/-- The interval evaluation of `|4 gam|` for arbitrary intervals. -/
theorem gamI_mem {N : ℕ} {v₀ v₁ v₂ w₀ w₁ : ℝ} {V₀ V₁ V₂ W₀ W₁ : Iv} (h0 : Mem v₀ V₀) (h1 : Mem v₁ V₁)
    (h2 : Mem v₂ V₂) (k0 : Mem w₀ W₀) (k1 : Mem w₁ W₁) (m1 : v₀ ≤ v₁) (m2 : v₁ ≤ v₂) (m3 : v₂ ≤ w₁)
    (m4 : v₁ ≤ w₀) :
    Mem |4 * gamAux v₀ v₁ v₂ w₀ w₁ (((2 * N : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
        (((2 * N + 4 : ℕ) : ℝ) / ((2 * N + 3 : ℕ) : ℝ)) (1 / 2 * (v₁ - v₀) * w₀)
        (1 / 2 * (v₂ - v₁) * w₁)| (gamI N V₀ V₁ V₂ W₀ W₁) := by
  have d0 := mem_sub h1 h0 m1
  have d1 := mem_sub h2 h1 m2
  have p0 := mem_mul d0 k0
  have p1 := mem_mul d1 k1
  have x1 := mem_sub k1 h2 m3
  have x2 := mem_sub k1 h1 (m2.trans m3)
  have y0 := mem_sub k0 h0 (m1.trans m4)
  have y1 := mem_sub k0 h1 m4
  have q0 := mem_ratI (n := 2 * N) (m := 2 * N + 1) (by omega) p0
  have q1 := mem_ratI (n := 2 * N + 4) (m := 2 * N + 3) (by omega) p1
  have hp := mem_add (mem_mul p1 (mem_add (mem_mul x1 p0) (mem_mul x2 q0)))
    (mem_mul p0 (mem_add (mem_add (mem_mul d0 (mem_add p1 q0)) (mem_mul y0 p1)) (mem_mul y1 q1)))
  have hn := mem_add (mem_mul p1 (mem_add (mem_add (mem_mul d1 (mem_add p0 q1)) (mem_mul x1 p1))
    (mem_mul x2 q1))) (mem_mul p0 (mem_add (mem_mul y0 p0) (mem_mul y1 q0)))
  have h := mem_abs hp hn
  generalize ((2 * N : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) = k₁ at h ⊢
  generalize ((2 * N + 4 : ℕ) : ℝ) / ((2 * N + 3 : ℕ) : ℝ) = k₂ at h ⊢
  have e : 4 * gamAux v₀ v₁ v₂ w₀ w₁ k₁ k₂ (1 / 2 * (v₁ - v₀) * w₀) (1 / 2 * (v₂ - v₁) * w₁)
      = (v₂ - v₁) * w₁ * ((w₁ - v₂) * ((v₁ - v₀) * w₀) + (w₁ - v₁) * ((v₁ - v₀) * w₀ * k₁))
        + (v₁ - v₀) * w₀ * ((v₁ - v₀) * ((v₂ - v₁) * w₁ + (v₁ - v₀) * w₀ * k₁)
          + (w₀ - v₀) * ((v₂ - v₁) * w₁) + (w₀ - v₁) * ((v₂ - v₁) * w₁ * k₂))
        - ((v₂ - v₁) * w₁ * ((v₂ - v₁) * ((v₁ - v₀) * w₀ + (v₂ - v₁) * w₁ * k₂)
          + (w₁ - v₂) * ((v₂ - v₁) * w₁) + (w₁ - v₁) * ((v₂ - v₁) * w₁ * k₂))
        + (v₁ - v₀) * w₀ * ((w₀ - v₀) * ((v₁ - v₀) * w₀) + (w₀ - v₁) * ((v₁ - v₀) * w₀ * k₁))) := by
    unfold gamAux
    ring
  rw [e]
  exact h

theorem gam_mem {N : ℕ} (hN : N < 64) : Mem |4 * gam N| (gI N) := by
  have h := gamI_mem (N := N) (v_mem (show N < 66 by omega)) (v_mem (show N + 1 < 66 by omega))
    (v_mem (show N + 2 < 66 by omega)) (w_mem (show N < 65 by omega))
    (w_mem (show N + 1 < 65 by omega)) (v_lt N).le (v_lt (N + 1)).le
    (v_le_w (N + 1) (N + 2) (by omega)) (v_le_w N (N + 1) (by omega))
  rw [← factor₁, ← factor₂] at h
  exact h

theorem denI_mem {w₀ w₁ d₀ d₁ : ℝ} {W₀ W₁ D₀ D₁ : Iv} (h0 : Mem w₀ W₀) (h1 : Mem w₁ W₁)
    (k0 : Mem d₀ D₀) (k1 : Mem d₁ D₁) : Mem (denR w₀ w₁ d₀ d₁) (denI W₀ W₁ D₀ D₁) :=
  mem_natI 4 (mem_mul (mem_mul (mem_mul h0 h0) (mem_mul h1 h1))
    (mem_mul (mem_mul k0 (mem_mul k0 k0)) (mem_mul k1 (mem_mul k1 k1))))

theorem den_mem {N : ℕ} (hN : N < 64) :
    Mem (denR (w N) (w (N + 1)) (Del N) (Del (N + 1))) (dI N) :=
  denI_mem (w_mem (show N < 65 by omega)) (w_mem (show N + 1 < 65 by omega))
    (mem_sub (v_mem (show N + 1 < 66 by omega)) (v_mem (show N < 66 by omega)) (v_lt N).le)
    (mem_sub (v_mem (show N + 2 < 66 by omega)) (v_mem (show N + 1 < 66 by omega)) (v_lt (N + 1)).le)

/-- Table of enclosures of `c_N(M)^2 / (N+M+1)`, `N < 64`. -/
def bTab : List Iv := eval% ((List.range 64).map fun N =>
  ((numI (N + 1) (gI N)).1 * S / (dI N).2, (numI (N + 1) (gI N)).2 * S / (dI N).1 + 1))

theorem okB : ((List.range 64).all fun N =>
    okQ (numI (N + 1) (gI N)) (dI N) (bTab.getD N (0, 0))) = true := by decide +kernel

theorem c_sq_quot (M N : ℕ) : c M N ^ 2 = ((N + M + 1 : ℕ) : ℝ)
    * (numR ((N + 1 : ℕ) : ℝ) |4 * gam N| / denR (w N) (w (N + 1)) (Del N) (Del (N + 1))) := by
  have h0 := w_pos N
  have h1 := w_pos (N + 1)
  have h2 := Del_pos N
  have h3 := Del_pos (N + 1)
  have e : numR ((N + 1 : ℕ) : ℝ) |4 * gam N| = ((N : ℝ) + 1) * (16 * gam N ^ 2) := by
    unfold numR
    rw [abs_mul_abs_self, Nat.cast_add, Nat.cast_one]
    ring
  have e2 : denR (w N) (w (N + 1)) (Del N) (Del (N + 1))
      = 4 * (w N ^ 2 * w (N + 1) ^ 2 * Del N ^ 3 * Del (N + 1) ^ 3) := by
    have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    unfold denR
    rw [e4]
    ring
  have e3 : ((N + M + 1 : ℕ) : ℝ) = (N : ℝ) + M + 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [c_sq, e, e2, e3, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Lower and upper bounds of `S c_N(M)^2`. -/
def qlo (M N : ℕ) : ℕ := (N + M + 1) * (bTab.getD N (0, 0)).1
def qhi (M N : ℕ) : ℕ := (N + M + 1) * (bTab.getD N (0, 0)).2

theorem denR_pos {w₀ w₁ d₀ d₁ : ℝ} (h0 : 0 < w₀) (h1 : 0 < w₁) (h2 : 0 < d₀) (h3 : 0 < d₁) :
    0 < denR w₀ w₁ d₀ d₁ := by
  unfold denR
  positivity

theorem c_sq_mem (M : ℕ) {N : ℕ} (hN : N < 64) :
    (qlo M N : ℝ) ≤ c M N ^ 2 * S ∧ c M N ^ 2 * S ≤ (qhi M N : ℝ) ∧ 0 < qlo M N := by
  have hnum : Mem (numR ((N + 1 : ℕ) : ℝ) |4 * gam N|) (numI (N + 1) (gI N)) :=
    mem_natI (N + 1) (mem_mul (gam_mem hN) (gam_mem hN))
  have h := okQ_mem (List.all_eq_true.1 okB N (List.mem_range.2 hN)) hnum (den_mem hN)
    (denR_pos (w_pos N) (w_pos (N + 1)) (Del_pos N) (Del_pos (N + 1)))
  have h1 := mem_natI (N + M + 1) h.1
  rw [← c_sq_quot M N] at h1
  exact ⟨h1.1, h1.2, Nat.mul_pos (Nat.succ_pos _) h.2⟩

end TU
