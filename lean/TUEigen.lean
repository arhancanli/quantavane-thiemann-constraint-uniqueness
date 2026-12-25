import TUTail
import TUJacobi
import TUInterval
/-! The eigenvalues of `C_30`, `C_31`, `C_32` near `1.1603562706`.

The upper and lower solutions on the sites `2 … 64` are lists of natural numbers (multiples of `10^(-40)`), computed when
the file is compiled. The inequalities they have to satisfy are evaluated by the kernel. For `N ≥ 64` the bound `c_tail` is used. -/
open Set
namespace TU

/-- `10^30`; `11603562696 * ten30` stands for `1.1603562696`. -/
def ten30 : ℕ := 1000000000000000000000000000000
def a31 : ℕ := 11603562696 * ten30
def b31 : ℕ := 11603562716 * ten30
def a30 : ℕ := 11603551706 * ten30
def b30 : ℕ := 11603573706 * ten30

/-- Upper solution at `A/S`, sites `64, 63, …, 2`, rounded up. -/
def upTab (A M : ℕ) : List ℕ :=
  (List.range 62).foldl (fun l j => (qhi M (63 - j) * S / (A - l.headD 0) + 1) :: l) [S / 8]
/-- Lower solution at `A/S`, rounded down. -/
def loTab (A M : ℕ) : List ℕ :=
  (List.range 62).foldl (fun l j => (qlo M (63 - j) * S / (A - l.headD 0)) :: l) [0]

def u31 : List ℕ := eval% (upTab a31 31)
def l31 : List ℕ := eval% (loTab a31 31)
def v31 : List ℕ := eval% (upTab b31 31)
def u30 : List ℕ := eval% (upTab a30 30)
def u32 : List ℕ := eval% (upTab a30 32)
def l32 : List ℕ := eval% (loTab b30 32)

/-- The site `N = j + 2` has the index `j`. -/
def upOK (A M : ℕ) (l : List ℕ) : Bool := (List.range 62).all fun j =>
  decide (l.getD (j + 1) 0 < A) &&
    decide (qhi M (j + 2) * S ≤ l.getD j 0 * (A - l.getD (j + 1) 0))
def loOK (A M : ℕ) (l : List ℕ) : Bool := (List.range 62).all fun j =>
  decide (l.getD (j + 1) 0 ≤ A) &&
    decide (l.getD j 0 * (A - l.getD (j + 1) 0) ≤ qlo M (j + 2) * S)

theorem u31_ok : upOK a31 31 u31 = true := by decide +kernel
theorem l31_ok : loOK a31 31 l31 = true := by decide +kernel
theorem v31_ok : upOK b31 31 v31 = true := by decide +kernel
theorem u30_ok : upOK a30 30 u30 = true := by decide +kernel
theorem u32_ok : upOK a30 32 u32 = true := by decide +kernel
theorem l32_ok : loOK b30 32 l32 = true := by decide +kernel

theorem u31_end : u31.getD 62 0 * 8 = S := by decide +kernel
theorem v31_end : v31.getD 62 0 * 8 = S := by decide +kernel
theorem u30_end : u30.getD 62 0 * 8 = S := by decide +kernel
theorem u32_end : u32.getD 62 0 * 8 = S := by decide +kernel
theorem l31_end : l31.getD 62 0 = 0 := by decide +kernel
theorem l32_end : l32.getD 62 0 = 0 := by decide +kernel

/-- The conditions at the sites 0, 1, 2. -/
theorem l31_bd : a31 ≤ l31.getD 0 0 ∧ a31 * a31 ≤ qlo 31 0 * S ∧
    a31 * (qhi 31 1 * S) ≤ (l31.getD 0 0 - a31) * (qlo 31 0 * S - a31 * a31) := by decide +kernel
theorem v31_bd : b31 ≤ v31.getD 0 0 ∧ b31 * b31 < qlo 31 0 * S ∧
    (v31.getD 0 0 - b31) * (qhi 31 0 * S - b31 * b31) ≤ b31 * (qlo 31 1 * S) := by decide +kernel
theorem u30_bd : u30.getD 0 0 ≤ a30 ∧ b30 * b30 < qlo 30 0 * S := by decide +kernel
theorem l32_bd : b30 ≤ l32.getD 0 0 ∧ b30 * b30 < qlo 32 0 * S ∧
    b30 * (qhi 32 1 * S) < (l32.getD 0 0 - b30) * (qlo 32 0 * S - b30 * b30) := by decide +kernel

/-! ### From the lists to real numbers -/

/-- The real sequence belonging to a list; `1/8` after the site 64. -/
noncomputable def lseq (l : List ℕ) (N : ℕ) : ℝ :=
  if N ≤ 64 then ((l.getD (N - 2) 0 : ℕ) : ℝ) / S else 1 / 8

theorem seq_le {l : List ℕ} {N : ℕ} (h : N ≤ 64) :
    lseq l N = ((l.getD (N - 2) 0 : ℕ) : ℝ) / S := ite_eq_left h
theorem seq_gt {l : List ℕ} {N : ℕ} (h : 64 < N) : lseq l N = 1 / 8 := ite_eq_right (not_le.2 h)
theorem seq_two (l : List ℕ) : lseq l 2 = ((l.getD 0 0 : ℕ) : ℝ) / S := seq_le (by norm_num)
theorem seq_last (l : List ℕ) : lseq l 64 = ((l.getD 62 0 : ℕ) : ℝ) / S := seq_le le_rfl

theorem seq_nonneg (l : List ℕ) (N : ℕ) : 0 ≤ lseq l N := by
  rcases le_or_gt N 64 with h | h
  · rw [seq_le h]
    exact div_nonneg (Nat.cast_nonneg _) S_pos.le
  · rw [seq_gt h]
    norm_num

theorem seq_end {l : List ℕ} (h : l.getD 62 0 * 8 = S) : lseq l 64 = 1 / 8 := by
  rw [seq_last, div_eq_iff S_pos.ne']
  have h1 : ((l.getD 62 0 : ℕ) : ℝ) * 8 = (S : ℝ) := by exact_mod_cast h
  linarith

theorem c_pos {M : ℕ} (hM : M ≤ 47) (N : ℕ) : 0 < c M N := by
  rcases lt_or_ge N 64 with h | h
  · refine lt_of_le_of_ne (c_nonneg M N) fun h0 => ?_
    obtain ⟨h1, -, h2⟩ := c_sq_mem M h
    have h3 : (0 : ℝ) < (qlo M N : ℝ) := Nat.cast_pos.2 h2
    have h4 : c M N ^ 2 * (S : ℝ) = 0 := by rw [← h0]; ring
    linarith
  · exact (c_tail h hM).1

/-- From `q S ≤ u (A - u')` to real numbers. -/
theorem lift_up {q u u' A : ℕ} {x : ℝ} (hx : x * S ≤ q) (h1 : u' < A) (h2 : q * S ≤ u * (A - u')) :
    x ≤ (u : ℝ) / S * ((A : ℝ) / S - (u' : ℝ) / S) := by
  have hS := S_pos
  have h3 : (q : ℝ) * S ≤ u * ((A : ℝ) - u') := by
    have h4 : ((q * S : ℕ) : ℝ) ≤ ((u * (A - u') : ℕ) : ℝ) := Nat.cast_le.2 h2
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h4
  have e : (u : ℝ) / S * ((A : ℝ) / S - (u' : ℝ) / S) = u * ((A : ℝ) - u') / (S * S) := by
    rw [← sub_div, div_mul_div_comm]
  rw [e, le_div_iff₀ (mul_pos hS hS)]
  calc x * (S * S) = x * S * S := by ring
    _ ≤ q * S := mul_le_mul_of_nonneg_right hx hS.le
    _ ≤ _ := h3

theorem lift_lo {q u u' A : ℕ} {x : ℝ} (hx : (q : ℝ) ≤ x * S) (h1 : u' ≤ A)
    (h2 : u * (A - u') ≤ q * S) : (u : ℝ) / S * ((A : ℝ) / S - (u' : ℝ) / S) ≤ x := by
  have hS := S_pos
  have h3 : u * ((A : ℝ) - u') ≤ (q : ℝ) * S := by
    have h4 : ((u * (A - u') : ℕ) : ℝ) ≤ ((q * S : ℕ) : ℝ) := Nat.cast_le.2 h2
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1] at h4
  have e : (u : ℝ) / S * ((A : ℝ) / S - (u' : ℝ) / S) = u * ((A : ℝ) - u') / (S * S) := by
    rw [← sub_div, div_mul_div_comm]
  rw [e, div_le_iff₀ (mul_pos hS hS)]
  calc u * ((A : ℝ) - u') ≤ q * S := h3
    _ ≤ x * S * S := mul_le_mul_of_nonneg_right hx hS.le
    _ = x * (S * S) := by ring

theorem upOK_step {A M : ℕ} {l : List ℕ} (h : upOK A M l = true) {N : ℕ} (h2 : 2 ≤ N) (h3 : N < 64) :
    lseq l (N + 1) < (A : ℝ) / S ∧ c M N ^ 2 ≤ lseq l N * ((A : ℝ) / S - lseq l (N + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  have h4 : (decide (l.getD (j + 1) 0 < A) &&
      decide (qhi M (j + 2) * S ≤ l.getD j 0 * (A - l.getD (j + 1) 0))) = true :=
    List.all_eq_true.1 h j (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
  have e1 : lseq l (j + 2 + 1) = ((l.getD (j + 1) 0 : ℕ) : ℝ) / S := seq_le (by omega)
  have e2 : lseq l (j + 2) = ((l.getD j 0 : ℕ) : ℝ) / S := seq_le (by omega)
  rw [e1, e2]
  exact ⟨div_lt_div_of_pos_right (Nat.cast_lt.2 h4.1) S_pos,
    lift_up (c_sq_mem M h3).2.1 h4.1 h4.2⟩

theorem loOK_step {A M : ℕ} {l : List ℕ} (h : loOK A M l = true) {N : ℕ} (h2 : 2 ≤ N) (h3 : N < 64) :
    0 ≤ lseq l N ∧ lseq l N * ((A : ℝ) / S - lseq l (N + 1)) ≤ c M N ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  have h4 : (decide (l.getD (j + 1) 0 ≤ A) &&
      decide (l.getD j 0 * (A - l.getD (j + 1) 0) ≤ qlo M (j + 2) * S)) = true :=
    List.all_eq_true.1 h j (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
  have e1 : lseq l (j + 2 + 1) = ((l.getD (j + 1) 0 : ℕ) : ℝ) / S := seq_le (by omega)
  have e2 : lseq l (j + 2) = ((l.getD j 0 : ℕ) : ℝ) / S := seq_le (by omega)
  refine ⟨seq_nonneg l _, ?_⟩
  rw [e1, e2]
  exact lift_lo (c_sq_mem M h3).1 h4.1 h4.2

theorem upper_of_list {A M : ℕ} {l : List ℕ} (hM : M ≤ 47) (hA : 9 / 8 ≤ (A : ℝ) / S)
    (h : upOK A M l = true) (hend : l.getD 62 0 * 8 = S) : Upper (c M) ((A : ℝ) / S) (lseq l) where
  pos := c_pos hM
  small N hN := (c_tail hN hM).2.trans (by norm_num)
  nine := hA
  nonneg N _ := seq_nonneg l N
  lt N hN := by
    rcases le_or_gt N 64 with h1 | h1
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      exact (upOK_step h (by omega) (by omega)).1
    · rw [seq_gt h1]
      linarith
  tail N hN := by
    rcases eq_or_lt_of_le hN with h1 | h1
    · rw [← h1, seq_end hend]
    · rw [seq_gt h1]
  step N hN := by
    rcases lt_or_ge N 64 with h1 | h1
    · exact (upOK_step h hN h1).2
    · have h2 : lseq l N = 1 / 8 := by
        rcases eq_or_lt_of_le h1 with h3 | h3
        · rw [← h3, seq_end hend]
        · exact seq_gt h3
      rw [h2, seq_gt (show 64 < N + 1 by omega)]
      have h4 := pow_le_pow_left₀ (c_nonneg M N) (c_tail h1 hM).2 2
      have h5 : (3421 / 10000 : ℝ) ^ 2 ≤ 1 / 8 := by norm_num
      linarith

theorem a31_real : (a31 : ℝ) / S = 11603562706 / 10 ^ 10 - 1 / 10 ^ 9 := by norm_num [a31, ten30, S]
theorem b31_real : (b31 : ℝ) / S = 11603562706 / 10 ^ 10 + 1 / 10 ^ 9 := by norm_num [b31, ten30, S]
theorem a30_real : (a30 : ℝ) / S = 11603562706 / 10 ^ 10 - 11 / 10 ^ 7 := by norm_num [a30, ten30, S]
theorem b30_real : (b30 : ℝ) / S = 11603562706 / 10 ^ 10 + 11 / 10 ^ 7 := by norm_num [b30, ten30, S]

/-- `b^2 < c_0^2`. -/
theorem sq_lt_c0 {M B : ℕ} (h : B * B < qlo M 0 * S) : ((B : ℝ) / S) ^ 2 < c M 0 ^ 2 := by
  have hS := S_pos
  have h1 : (B : ℝ) * B < qlo M 0 * S := by exact_mod_cast h
  have h2 := (c_sq_mem M (show 0 < 64 by norm_num)).1
  rw [div_pow, div_lt_iff₀ (pow_pos hS 2)]
  calc (B : ℝ) ^ 2 = B * B := sq _
    _ < qlo M 0 * S := h1
    _ ≤ c M 0 ^ 2 * S * S := mul_le_mul_of_nonneg_right h2 hS.le
    _ = c M 0 ^ 2 * (S : ℝ) ^ 2 := by ring

/-- Scaling of the boundary terms, `s > 0`. -/
theorem bd_scale₁ {s : ℝ} (hs : 0 < s) (u A C : ℝ) :
    (u / s - A / s) * (C - (A / s) ^ 2) = (u - A) * (C * s * s - A * A) / s ^ 3 := by
  rw [eq_div_iff (pow_pos hs 3).ne', ← sub_div, div_pow]
  have h1 : (u - A) / s * s = u - A := div_mul_cancel₀ _ hs.ne'
  have h2 : A ^ 2 / s ^ 2 * s ^ 2 = A ^ 2 := div_mul_cancel₀ _ (pow_pos hs 2).ne'
  linear_combination (C - A ^ 2 / s ^ 2) * s ^ 2 * h1 - (u - A) * h2

theorem bd_scale₂ {s : ℝ} (hs : 0 < s) (A C : ℝ) : A / s * C = A * (C * s * s) / s ^ 3 := by
  rw [eq_div_iff (pow_pos hs 3).ne']
  have h1 : A / s * s = A := div_mul_cancel₀ _ hs.ne'
  linear_combination C * s ^ 2 * h1

/-- The boundary inequality for a lower solution. -/
theorem bd_lower {M A u : ℕ} (h1 : A ≤ u) (h2 : A * A ≤ qlo M 0 * S) :
    (((u - A) * (qlo M 0 * S - A * A) : ℕ) : ℝ) / (S : ℝ) ^ 3
        ≤ ((u : ℝ) / S - (A : ℝ) / S) * (c M 0 ^ 2 - ((A : ℝ) / S) ^ 2)
      ∧ (A : ℝ) / S * c M 1 ^ 2 ≤ ((A * (qhi M 1 * S) : ℕ) : ℝ) / (S : ℝ) ^ 3 := by
  have hS := S_pos
  have k0 := (c_sq_mem M (show 0 < 64 by norm_num)).1
  have k1 := (c_sq_mem M (show 1 < 64 by norm_num)).2.1
  have hu : (0 : ℝ) ≤ (u : ℝ) - A := sub_nonneg.2 (Nat.cast_le.2 h1)
  rw [bd_scale₁ hS, bd_scale₂ hS, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  constructor
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hu) (pow_pos hS 3).le
    have := mul_le_mul_of_nonneg_right k0 hS.le
    linarith
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right k1 hS.le) (Nat.cast_nonneg _)) (pow_pos hS 3).le

/-- The boundary inequality for an upper solution. -/
theorem bd_upper {M B u : ℕ} (h1 : B ≤ u) (h2 : B * B ≤ qlo M 0 * S) :
    ((u : ℝ) / S - (B : ℝ) / S) * (c M 0 ^ 2 - ((B : ℝ) / S) ^ 2)
        ≤ (((u - B) * (qhi M 0 * S - B * B) : ℕ) : ℝ) / (S : ℝ) ^ 3
      ∧ ((B * (qlo M 1 * S) : ℕ) : ℝ) / (S : ℝ) ^ 3 ≤ (B : ℝ) / S * c M 1 ^ 2 := by
  have hS := S_pos
  obtain ⟨k0, k0', -⟩ := c_sq_mem M (show 0 < 64 by norm_num)
  have k1 := (c_sq_mem M (show 1 < 64 by norm_num)).1
  have hu : (0 : ℝ) ≤ (u : ℝ) - B := sub_nonneg.2 (Nat.cast_le.2 h1)
  have h3 : B * B ≤ qhi M 0 * S := h2.trans
    (Nat.mul_le_mul_right S (Nat.cast_le.1 (k0.trans k0')))
  rw [bd_scale₁ hS, bd_scale₂ hS, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h3, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  constructor
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hu) (pow_pos hS 3).le
    have := mul_le_mul_of_nonneg_right k0' hS.le
    linarith
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right k1 hS.le) (Nat.cast_nonneg _)) (pow_pos hS 3).le

/-! ### The three matrices -/

theorem bd31_lower : 0 ≤ bd (c 31) ((a31 : ℝ) / S) (lseq l31 2) := by
  obtain ⟨h1, h2, h3⟩ := l31_bd
  obtain ⟨k1, k2⟩ := bd_lower h1 h2
  have h4 := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 h3) (pow_pos S_pos 3).le
  rw [seq_two]
  unfold bd
  exact sub_nonneg.2 ((k2.trans h4).trans k1)

theorem bd31_upper : bd (c 31) ((b31 : ℝ) / S) (lseq v31 2) ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := v31_bd
  obtain ⟨k1, k2⟩ := bd_upper h1 h2.le
  have h4 := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 h3) (pow_pos S_pos 3).le
  rw [seq_two]
  unfold bd
  exact sub_nonpos.2 ((k1.trans h4).trans k2)

theorem seq_zero {l : List ℕ} (h : l.getD 62 0 = 0) : lseq l 64 ≤ 0 := by
  rw [seq_last, h, Nat.cast_zero, zero_div]

theorem C31 : ∃! s, s ∈ Icc ((a31 : ℝ) / S) ((b31 : ℝ) / S) ∧ ∃ f, IsEigenvector (c 31) s f := by
  have hU := upper_of_list (M := 31) (by norm_num) (by rw [a31_real]; norm_num) u31_ok u31_end
  exact unique_eigenvalue (L := lseq l31) (V := lseq v31) hU (by rw [a31_real, b31_real]; norm_num)
    (sq_lt_c0 v31_bd.2.1) (seq_zero l31_end) (fun N h2 h3 => loOK_step l31_ok h2 h3) bd31_lower
    (seq_end v31_end).ge (fun N h2 h3 => ⟨seq_nonneg _ _, upOK_step v31_ok h2 h3⟩) bd31_upper

theorem C30 : ∀ s ∈ Icc ((a30 : ℝ) / S) ((b30 : ℝ) / S), ¬ ∃ f, IsEigenvector (c 30) s f := by
  have hU := upper_of_list (M := 30) (by norm_num) (by rw [a30_real]; norm_num) u30_ok u30_end
  refine no_eigenvalue_low hU (sq_lt_c0 u30_bd.2) ?_
  rw [seq_two]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 u30_bd.1) S_pos.le

theorem C32 : ∀ s ∈ Icc ((a30 : ℝ) / S) ((b30 : ℝ) / S), ¬ ∃ f, IsEigenvector (c 32) s f := by
  have hU := upper_of_list (M := 32) (by norm_num) (by rw [a30_real]; norm_num) u32_ok u32_end
  obtain ⟨h1, h2, h3⟩ := l32_bd
  obtain ⟨k1, k2⟩ := bd_lower h1 h2.le
  have h4 := div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).2 h3) (pow_pos S_pos 3)
  refine no_eigenvalue_high (L := lseq l32) hU (sq_lt_c0 h2) (seq_zero l32_end)
    (fun N h5 h6 => loOK_step l32_ok h5 h6) ?_ ?_
  · rw [seq_two]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 h1) S_pos.le
  · rw [seq_two]
    exact (k2.trans_lt h4).trans_le k1

end TU
