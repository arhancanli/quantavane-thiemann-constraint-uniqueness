import Mathlib
/-! Eigenvalues of a Jacobi matrix with zero diagonal and positive off-diagonal entries `c 0, c 1, …`.

`pol c s` is the solution of the recurrence with first component one. An upper solution `U` at `a` (structure `Upper`)
gives for every `s ≥ a` a bounded solution `x` of `x N (s - x (N+1)) = c N ^ 2`, `N ≥ 2` (structure `Weyl`; `x N` stands
for `c N f (N+1) / f N`). The number `s` is an eigenvalue if and only if `bd c s (x 2) = 0`, where
`bd c s x = (x - s) (c 0 ^ 2 - s ^ 2) - s c 1 ^ 2`. Solutions are found by compactness, uniqueness follows because
`x 2` decreases with `s`. No spectral theory is used. -/
open Filter Topology Set
namespace TU

/-- `f` is an eigenvector for `s`: not zero, square summable, and `(C f) N = s f N` for all `N`. -/
def IsEigenvector (c : ℕ → ℝ) (s : ℝ) (f : ℕ → ℂ) : Prop :=
  f ≠ 0 ∧ (Summable fun N => ‖f N‖ ^ 2) ∧ (c 0 : ℂ) * f 1 = s * f 0 ∧
    ∀ N, (c N : ℂ) * f N + (c (N + 1) : ℂ) * f (N + 2) = s * f (N + 1)

/-- The solution of the recurrence with first component one. -/
noncomputable def pol (c : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => s / c 0
  | (N + 2) => (s * pol c s (N + 1) - c N * pol c s N) / c (N + 1)

variable {c : ℕ → ℝ} {a b s : ℝ} {U : ℕ → ℝ}

theorem pol_zero : pol c s 0 = 1 := by rw [pol]

theorem pol_one (hc : ∀ N, 0 < c N) : c 0 * pol c s 1 = s := by
  rw [pol]
  exact mul_div_cancel₀ _ (hc 0).ne'

theorem pol_add_two (hc : ∀ N, 0 < c N) (N : ℕ) :
    c (N + 1) * pol c s (N + 2) = s * pol c s (N + 1) - c N * pol c s N := by
  rw [pol]
  exact mul_div_cancel₀ _ (hc (N + 1)).ne'

/-- Every eigenvector is a multiple of `pol c s`. In particular eigenvalues are simple. -/
theorem eigenvector_eq (hc : ∀ N, 0 < c N) {f : ℕ → ℂ} (h : IsEigenvector c s f) :
    ∀ N, f N = f 0 * (pol c s N : ℂ) := by
  have key : ∀ N, f N = f 0 * (pol c s N : ℂ) ∧ f (N + 1) = f 0 * (pol c s (N + 1) : ℂ) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by rw [pol_zero, Complex.ofReal_one, mul_one], ?_⟩
      show f 1 = f 0 * (pol c s 1 : ℂ)
      have h0 : (c 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc 0).ne'
      have e : (c 0 : ℂ) * (pol c s 1 : ℂ) = s := by exact_mod_cast pol_one (s := s) hc
      refine mul_left_cancel₀ h0 ?_
      linear_combination h.2.2.1 - f 0 * e
    | succ N ih =>
      refine ⟨ih.2, ?_⟩
      show f (N + 2) = f 0 * (pol c s (N + 2) : ℂ)
      have h0 : (c (N + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc (N + 1)).ne'
      have e : (c (N + 1) : ℂ) * (pol c s (N + 2) : ℂ)
          = s * (pol c s (N + 1) : ℂ) - (c N : ℂ) * (pol c s N : ℂ) := by
        exact_mod_cast pol_add_two (s := s) hc N
      refine mul_left_cancel₀ h0 ?_
      linear_combination h.2.2.2 N - (c N : ℂ) * ih.1 + (s : ℂ) * ih.2 - f 0 * e
  exact fun N => (key N).1

/-- `s` is an eigenvalue if and only if `pol c s` is square summable. -/
theorem eigenvalue_iff (hc : ∀ N, 0 < c N) :
    (∃ f, IsEigenvector c s f) ↔ Summable fun N => pol c s N ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 := eigenvector_eq hc hf
    have h0 : f 0 ≠ 0 := fun h => hf.1 (funext fun N =>
      (h1 N).trans ((congrArg (fun q : ℂ => q * (pol c s N : ℂ)) h).trans (zero_mul _)))
    have h2 : 0 < ‖f 0‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    have h3 := hf.2.1.mul_left (‖f 0‖ ^ 2)⁻¹
    refine h3.congr fun N => ?_
    rw [h1 N, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_mul_cancel_left₀ h2.ne']
  · intro h
    refine ⟨fun N => (pol c s N : ℂ), fun h0 => ?_, ?_, ?_, fun N => ?_⟩
    · have h1 : (pol c s 0 : ℂ) = 0 := congrFun h0 0
      rw [pol_zero, Complex.ofReal_one] at h1
      exact one_ne_zero h1
    · refine h.congr fun N => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · have e : c 0 * pol c s 1 = s * pol c s 0 := by rw [pol_one hc, pol_zero, mul_one]
      show (c 0 : ℂ) * (pol c s 1 : ℂ) = s * (pol c s 0 : ℂ)
      exact_mod_cast e
    · have e : c N * pol c s N + c (N + 1) * pol c s (N + 2) = s * pol c s (N + 1) := by
        rw [pol_add_two hc]
        ring
      show (c N : ℂ) * (pol c s N : ℂ) + (c (N + 1) : ℂ) * (pol c s (N + 2) : ℂ)
        = s * (pol c s (N + 1) : ℂ)
      exact_mod_cast e

/-! ### Upper solutions and truncated solutions -/

/-- An upper solution at `a`; it is constant or smaller than `1/8` for `N ≥ 64`. -/
structure Upper (c : ℕ → ℝ) (a : ℝ) (U : ℕ → ℝ) : Prop where
  pos : ∀ N, 0 < c N
  small : ∀ N, 64 ≤ N → c N ≤ 1 / 2
  nine : 9 / 8 ≤ a
  nonneg : ∀ N, 2 ≤ N → 0 ≤ U N
  lt : ∀ N, 3 ≤ N → U N < a
  tail : ∀ N, 64 ≤ N → U N ≤ 1 / 8
  step : ∀ N, 2 ≤ N → c N ^ 2 ≤ U N * (a - U (N + 1))

/-- `x N (s - x (N+1)) = c N ^ 2` for `N ≥ 2`, with `0 ≤ x N ≤ U N`. -/
structure Weyl (c : ℕ → ℝ) (s : ℝ) (U x : ℕ → ℝ) : Prop where
  nonneg : ∀ N, 2 ≤ N → 0 ≤ x N
  le : ∀ N, 2 ≤ N → x N ≤ U N
  eq : ∀ N, 2 ≤ N → x N * (s - x (N + 1)) = c N ^ 2

/-- Backward recursion from the site `K`, `j` steps. -/
noncomputable def bk (c : ℕ → ℝ) (K : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | (j + 1) => c (K - (j + 1)) ^ 2 / (s - bk c K s j)

/-- The truncated solution at the site `N`, zero for `N ≥ K`. -/
noncomputable def tr (c : ℕ → ℝ) (K : ℕ) (s : ℝ) (N : ℕ) : ℝ := bk c K s (K - N)

theorem tr_top {K N : ℕ} (h : K ≤ N) : tr c K s N = 0 := by
  unfold tr
  rw [Nat.sub_eq_zero_of_le h, bk]

theorem tr_eq {K N : ℕ} (h : N < K) : tr c K s N = c N ^ 2 / (s - tr c K s (N + 1)) := by
  have e : K - N = K - (N + 1) + 1 := by omega
  have e2 : K - (K - (N + 1) + 1) = N := by omega
  unfold tr
  rw [e, bk, e2]

theorem tr_mem (hU : Upper c a U) (hs : a ≤ s) (K : ℕ) :
    ∀ j N, K - N = j → 2 ≤ N → 0 ≤ tr c K s N ∧ tr c K s N ≤ U N := by
  intro j
  induction j with
  | zero =>
    intro N hN h2
    rw [tr_top (by omega)]
    exact ⟨le_rfl, hU.nonneg N h2⟩
  | succ j ih =>
    intro N hN h2
    obtain ⟨h3, h4⟩ := ih (N + 1) (by omega) (by omega)
    have h5 := hU.lt (N + 1) (by omega)
    have h6 : 0 < s - tr c K s (N + 1) := by linarith
    rw [tr_eq (by omega)]
    refine ⟨div_nonneg (sq_nonneg _) h6.le, ?_⟩
    rw [div_le_iff₀ h6]
    exact (hU.step N h2).trans (mul_le_mul_of_nonneg_left (by linarith) (hU.nonneg N h2))

theorem tr_den (hU : Upper c a U) (hs : a ≤ s) (K : ℕ) {N : ℕ} (h2 : 2 ≤ N) :
    0 < s - tr c K s (N + 1) := by
  have h1 := (tr_mem hU hs K _ (N + 1) rfl (by omega)).2
  have h3 := hU.lt (N + 1) (by omega)
  linarith

theorem tr_mul (hU : Upper c a U) (hs : a ≤ s) {K N : ℕ} (h2 : 2 ≤ N) (hK : N < K) :
    tr c K s N * (s - tr c K s (N + 1)) = c N ^ 2 := by
  rw [tr_eq hK]
  exact div_mul_cancel₀ _ (tr_den hU hs K h2).ne'

theorem tr_continuousOn (hU : Upper c a U) (K : ℕ) :
    ∀ j N, K - N = j → 2 ≤ N → ContinuousOn (fun s => tr c K s N) (Icc a b) := by
  intro j
  induction j with
  | zero =>
    intro N hN _
    have e : (fun s => tr c K s N) = fun _ => (0 : ℝ) := funext fun s => tr_top (by omega)
    rw [e]
    exact continuousOn_const
  | succ j ih =>
    intro N hN h2
    have e : (fun s => tr c K s N) = fun s => c N ^ 2 / (s - tr c K s (N + 1)) :=
      funext fun s => tr_eq (by omega)
    rw [e]
    have h3 : ContinuousOn (fun s : ℝ => s - tr c K s (N + 1)) (Icc a b) :=
      continuousOn_id.sub (ih (N + 1) (by omega) (by omega))
    exact continuousOn_const.div h3 fun s hs => (tr_den hU hs.1 K h2).ne'

/-! ### Compactness -/

/-- Boxes for the pair of `s` (component 0) and `x` (components `N ≥ 2`). -/
def box (a b : ℝ) (U : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => Icc a b
  | 1 => Icc 0 0
  | (N + 2) => Icc 0 (U (N + 2))

theorem isCompact_box (a b : ℝ) (U : ℕ → ℝ) : ∀ N, IsCompact (box a b U N)
  | 0 => isCompact_Icc
  | 1 => isCompact_Icc
  | (_ + 2) => isCompact_Icc

theorem box_ge {N : ℕ} (h2 : 2 ≤ N) : box a b U N = Icc 0 (U N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rfl

/-- If the equations up to every `K` can be solved in the boxes, all of them can be solved. -/
theorem exists_of_truncated {B : Set (ℝ × ℝ)} (hB : IsClosed B)
    (h : ∀ K : ℕ, ∃ z : ℕ → ℝ, (∀ N, z N ∈ box a b U N) ∧ (z 0, z 2) ∈ B ∧
      ∀ N, 2 ≤ N → N < K → z N * (z 0 - z (N + 1)) = c N ^ 2) :
    ∃ z : ℕ → ℝ, (∀ N, z N ∈ box a b U N) ∧ (z 0, z 2) ∈ B ∧
      ∀ N, 2 ≤ N → z N * (z 0 - z (N + 1)) = c N ^ 2 := by
  let t : ℕ → Set (ℕ → ℝ) := fun K =>
    (Set.pi Set.univ (box a b U) ∩ (fun z : ℕ → ℝ => (z 0, z 2)) ⁻¹' B) ∩
      ⋂ N : ℕ, ⋂ (_ : 2 ≤ N), ⋂ (_ : N < K), {z : ℕ → ℝ | z N * (z 0 - z (N + 1)) = c N ^ 2}
  have hmem : ∀ K z, z ∈ t K ↔ (∀ N, z N ∈ box a b U N) ∧ (z 0, z 2) ∈ B ∧
      ∀ N, 2 ≤ N → N < K → z N * (z 0 - z (N + 1)) = c N ^ 2 := by
    intro K z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun N => h1 N (Set.mem_univ N), h2, fun N a1 a2 =>
        Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 h3 N) a1) a2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun N _ => h1 N, h2⟩, Set.mem_iInter.2 fun N => Set.mem_iInter.2 fun a1 =>
        Set.mem_iInter.2 fun a2 => h3 N a1 a2⟩
  have hclosed : ∀ K, IsClosed (t K) := fun K =>
    ((isClosed_set_pi fun N _ => (isCompact_box a b U N).isClosed).inter
      (hB.preimage (f := fun z : ℕ → ℝ => (z 0, z 2)) (by fun_prop))).inter
      (isClosed_iInter fun N => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const)
  have hcomp : IsCompact (t 0) :=
    (isCompact_univ_pi fun N => isCompact_box a b U N).of_isClosed_subset (hclosed 0)
      fun z hz N _ => ((hmem 0 z).1 hz).1 N
  have hanti : ∀ K, t (K + 1) ⊆ t K := fun K z hz => by
    rw [hmem] at hz ⊢
    exact ⟨hz.1, hz.2.1, fun N h1 h2 => hz.2.2 N h1 (by omega)⟩
  have hne : ∀ K, (t K).Nonempty := fun K => by
    obtain ⟨z, hz⟩ := h K
    exact ⟨z, (hmem K z).2 hz⟩
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hanti hne hcomp hclosed
  have hz' := fun K => (hmem K z).1 (Set.mem_iInter.1 hz K)
  exact ⟨z, (hz' 0).1, (hz' 0).2.1, fun N h2 => (hz' (N + 1)).2.2 N h2 (Nat.lt_succ_self N)⟩

/-- `s` and the truncated solution as one sequence. -/
noncomputable def trunc (c : ℕ → ℝ) (K : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => 0
  | (N + 2) => tr c K s (N + 2)

theorem trunc_ge {K N : ℕ} (h2 : 2 ≤ N) : trunc c K s N = tr c K s N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rfl

theorem trunc_zero {K : ℕ} : trunc c K s 0 = s := rfl

theorem trunc_box (hU : Upper c a U) (hs : a ≤ s) {a' : ℝ} (hs' : s ∈ Icc a' b) (K : ℕ) :
    ∀ N, trunc c K s N ∈ box a' b U N
  | 0 => by
    show s ∈ Icc a' b
    exact hs'
  | 1 => by
    show (0 : ℝ) ∈ Icc (0 : ℝ) 0
    exact ⟨le_rfl, le_rfl⟩
  | (N + 2) => by
    show tr c K s (N + 2) ∈ Icc 0 (U (N + 2))
    exact tr_mem hU hs K _ (N + 2) rfl (by omega)

theorem trunc_mul (hU : Upper c a U) (hs : a ≤ s) {K N : ℕ} (h2 : 2 ≤ N) (hK : N < K) :
    trunc c K s N * (trunc c K s 0 - trunc c K s (N + 1)) = c N ^ 2 := by
  rw [trunc_zero, trunc_ge h2, trunc_ge (by omega)]
  exact tr_mul hU hs h2 hK

theorem weyl_of_box {z : ℕ → ℝ} (h1 : ∀ N, z N ∈ box a b U N)
    (h2 : ∀ N, 2 ≤ N → z N * (z 0 - z (N + 1)) = c N ^ 2) : Weyl c (z 0) U z where
  nonneg N hN := by
    have h := h1 N
    rw [box_ge hN] at h
    exact h.1
  le N hN := by
    have h := h1 N
    rw [box_ge hN] at h
    exact h.2
  eq := h2

/-- For every `s ≥ a` there is a bounded solution. -/
theorem weyl_exists (hU : Upper c a U) (hs : a ≤ s) : ∃ x, Weyl c s U x := by
  obtain ⟨z, h1, -, h2⟩ := exists_of_truncated (a := s) (b := s) (U := U) (c := c)
    (B := Set.univ) isClosed_univ fun K =>
    ⟨trunc c K s, trunc_box hU hs ⟨le_rfl, le_rfl⟩ K, Set.mem_univ _,
      fun N h2 hK => trunc_mul hU hs h2 hK⟩
  have h0' : z 0 ∈ Icc s s := h1 0
  have h0 : z 0 = s := le_antisymm h0'.2 h0'.1
  have h3 := weyl_of_box h1 h2
  rw [h0] at h3
  exact ⟨z, h3⟩

/-- The boundary function: `s` is an eigenvalue if and only if it vanishes at `x = x 2`. -/
def bd (c : ℕ → ℝ) (s x : ℝ) : ℝ := (x - s) * (c 0 ^ 2 - s ^ 2) - s * c 1 ^ 2

/-- A zero of the boundary function in an interval, by the intermediate value theorem and compactness. -/
theorem weyl_root (hU : Upper c a U) (hab : a ≤ b)
    (h1 : ∀ K, 64 ≤ K → 0 ≤ bd c a (tr c K a 2)) (h2 : ∀ K, 64 ≤ K → bd c b (tr c K b 2) ≤ 0) :
    ∃ s ∈ Icc a b, ∃ x, Weyl c s U x ∧ bd c s (x 2) = 0 := by
  have hB : IsClosed {p : ℝ × ℝ | bd c p.1 p.2 = 0} := by
    refine isClosed_eq ?_ continuous_const
    unfold bd
    fun_prop
  obtain ⟨z, h3, h4, h5⟩ := exists_of_truncated (a := a) (b := b) (U := U) (c := c) hB fun K => by
    have hK : 64 ≤ max K 64 := le_max_right K 64
    have hf : ContinuousOn (fun s => bd c s (tr c (max K 64) s 2)) (Icc a b) := by
      have h6 := tr_continuousOn (b := b) hU (max K 64) _ 2 rfl le_rfl
      have h7 : ContinuousOn (fun s : ℝ => s) (Icc a b) := continuousOn_id
      unfold bd
      exact ((h6.sub h7).mul (continuousOn_const.sub (h7.pow 2))).sub (h7.mul continuousOn_const)
    obtain ⟨s, hs, h8⟩ := intermediate_value_Icc' hab hf ⟨h2 _ hK, h1 _ hK⟩
    refine ⟨trunc c (max K 64) s, trunc_box hU hs.1 hs _, ?_, fun N h9 h10 => ?_⟩
    · show bd c (trunc c (max K 64) s 0) (trunc c (max K 64) s 2) = 0
      rw [trunc_zero, trunc_ge le_rfl]
      exact h8
    · exact trunc_mul hU hs.1 h9 (lt_of_lt_of_le h10 (le_max_left K 64))
  exact ⟨z 0, h3 0, z, weyl_of_box h3 h5, h4⟩

/-! ### Comparison with finite sequences, downwards from the site 64 -/

theorem lower_le {L x : ℕ → ℝ} (hc : ∀ N, 0 < c N) (hL0 : L 64 ≤ x 64)
    (hL : ∀ N, 2 ≤ N → N < 64 → 0 ≤ L N ∧ L N * (s - L (N + 1)) ≤ c N ^ 2)
    (hx : ∀ N, 2 ≤ N → N < 64 → 0 ≤ x N ∧ x N * (s - x (N + 1)) = c N ^ 2) :
    ∀ j N, N + j = 64 → 2 ≤ N → L N ≤ x N := by
  intro j
  induction j with
  | zero =>
    intro N hN _
    have e : N = 64 := by omega
    rw [e]
    exact hL0
  | succ j ih =>
    intro N hN h2
    have h3 := ih (N + 1) (by omega) (by omega)
    obtain ⟨h4, h5⟩ := hL N h2 (by omega)
    obtain ⟨h6, h7⟩ := hx N h2 (by omega)
    have h8 : 0 < c N ^ 2 := pow_pos (hc N) 2
    have h9 : 0 < s - x (N + 1) := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos h6 (not_lt.1 h)
      linarith
    refine le_of_mul_le_mul_right ?_ h9
    rw [h7]
    exact (mul_le_mul_of_nonneg_left (by linarith) h4).trans h5

theorem upper_le {V x : ℕ → ℝ} (hV0 : x 64 ≤ V 64)
    (hV : ∀ N, 2 ≤ N → N < 64 → 0 ≤ V N ∧ V (N + 1) < s ∧ c N ^ 2 ≤ V N * (s - V (N + 1)))
    (hx : ∀ N, 2 ≤ N → N < 64 → x N * (s - x (N + 1)) = c N ^ 2) :
    ∀ j N, N + j = 64 → 2 ≤ N → x N ≤ V N := by
  intro j
  induction j with
  | zero =>
    intro N hN _
    have e : N = 64 := by omega
    rw [e]
    exact hV0
  | succ j ih =>
    intro N hN h2
    have h3 := ih (N + 1) (by omega) (by omega)
    obtain ⟨h4, h5, h6⟩ := hV N h2 (by omega)
    refine le_of_mul_le_mul_right ?_ (show 0 < s - x (N + 1) by linarith)
    rw [hx N h2 (by omega)]
    exact h6.trans (mul_le_mul_of_nonneg_left (by linarith) h4)

/-! ### Eigenvalues and the boundary function -/

section weyl
variable {x : ℕ → ℝ}

theorem weyl_pos (hU : Upper c a U) (hx : Weyl c s U x) {N : ℕ} (h2 : 2 ≤ N) : 0 < x N := by
  refine lt_of_le_of_ne (hx.nonneg N h2) fun h => ?_
  have h1 := hx.eq N h2
  rw [← h, zero_mul] at h1
  exact (pow_pos (hU.pos N) 2).ne h1

/-- In the tail `x N ≤ c N / 2`. -/
theorem weyl_tail (hU : Upper c a U) (hs : a ≤ s) (hx : Weyl c s U x) {N : ℕ} (h : 64 ≤ N) :
    x N ≤ c N / 2 := by
  have h1 := hx.eq N (by omega)
  have h2 := (hx.le (N + 1) (by omega)).trans (hU.tail (N + 1) (by omega))
  have h3 := hU.nine
  have h4 : x N * 1 ≤ x N * (s - x (N + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (hx.nonneg N (by omega))
  have h5 : c N * c N ≤ c N * (1 / 2) :=
    mul_le_mul_of_nonneg_left (hU.small N h) (hU.pos N).le
  rw [h1] at h4
  have h6 : c N ^ 2 = c N * c N := sq (c N)
  linarith

/-- The defect `c N g (N+1) - x N g N` of the solution `g = pol c s`. -/
noncomputable def dfc (c : ℕ → ℝ) (s : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  c N * pol c s (N + 1) - x N * pol c s N

theorem dfc_step (hU : Upper c a U) (hx : Weyl c s U x) {N : ℕ} (h2 : 2 ≤ N) :
    x N * dfc c s x (N + 1) = c N * dfc c s x N := by
  have h1 := hx.eq N h2
  have h3 := pol_add_two (s := s) hU.pos N
  unfold dfc
  linear_combination x N * h3 + pol c s (N + 1) * h1

/-- The defect at the site 2 and the boundary function. -/
theorem bd_eq (hU : Upper c a U) (x : ℕ → ℝ) :
    bd c s (x 2) = c 0 * c 1 * dfc c s x 2 := by
  have e1 := pol_one (s := s) hU.pos
  have e2 : c 1 * pol c s 2 = s * pol c s 1 - c 0 * pol c s 0 := pol_add_two hU.pos 0
  have e3 : c 2 * pol c s 3 = s * pol c s 2 - c 1 * pol c s 1 := pol_add_two hU.pos 1
  rw [pol_zero] at e2
  show (x 2 - s) * (c 0 ^ 2 - s ^ 2) - s * c 1 ^ 2
    = c 0 * c 1 * (c 2 * pol c s 3 - x 2 * pol c s 2)
  linear_combination (x 2 - s) * c 0 * e2 + (x 2 - s) * s * e1 - c 0 * c 1 * e3 + c 1 ^ 2 * e1

/-- An eigenvalue is a zero of the boundary function. -/
theorem bd_of_summable (hU : Upper c a U) (hs : a ≤ s) (hx : Weyl c s U x)
    (h : Summable fun N => pol c s N ^ 2) : bd c s (x 2) = 0 := by
  have h1 : ∀ N, 64 ≤ N → |dfc c s x N| ≤ |dfc c s x (N + 1)| := fun N hN => by
    have h2 := dfc_step hU hx (show 2 ≤ N by omega)
    have h3 := congrArg abs h2
    rw [abs_mul, abs_mul, abs_of_nonneg (hx.nonneg N (by omega)), abs_of_pos (hU.pos N)] at h3
    have h4 := weyl_tail hU hs hx hN
    have h5 := hU.pos N
    refine le_of_mul_le_mul_left ?_ h5
    rw [← h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h2 : ∀ k, |dfc c s x 64| ≤ |dfc c s x (64 + k)| := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (h1 (64 + k) (by omega))
  have h3 : ∀ k, |dfc c s x 64| ^ 2
      ≤ 2 * (pol c s (k + 65) ^ 2 + pol c s (k + 64) ^ 2) := by
    intro k
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (h2 k) 2
    rw [show 64 + k = k + 64 by omega, sq_abs (dfc c s x (k + 64))] at h4
    refine h4.trans ?_
    have h5 := hU.pos (k + 64)
    have h6 := hU.small (k + 64) (by omega)
    have h7 := hx.nonneg (k + 64) (by omega)
    have h8 := (hx.le (k + 64) (by omega)).trans (hU.tail (k + 64) (by omega))
    have h9 : (c (k + 64) * pol c s (k + 65)) ^ 2 ≤ pol c s (k + 65) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h5.le (by linarith))
    have h10 : (x (k + 64) * pol c s (k + 64)) ^ 2 ≤ pol c s (k + 64) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h7 (by linarith))
    have h11 : dfc c s x (k + 64)
        = c (k + 64) * pol c s (k + 65) - x (k + 64) * pol c s (k + 64) := rfl
    rw [h11]
    have h12 := sq_nonneg (c (k + 64) * pol c s (k + 65) + x (k + 64) * pol c s (k + 64))
    linarith
  have h4 : Tendsto (fun k => 2 * (pol c s (k + 65) ^ 2 + pol c s (k + 64) ^ 2)) atTop (𝓝 0) := by
    have h5 := h.tendsto_atTop_zero
    have h6 := (((tendsto_add_atTop_iff_nat 65).2 h5).add
      ((tendsto_add_atTop_iff_nat 64).2 h5)).const_mul 2
    rwa [add_zero, mul_zero] at h6
  have h5 : |dfc c s x 64| ^ 2 ≤ 0 := ge_of_tendsto' h4 h3
  have h6 : dfc c s x 64 = 0 := by
    have h7 := le_antisymm h5 (sq_nonneg _)
    exact abs_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)
  have h7 : ∀ j N, N + j = 64 → 2 ≤ N → dfc c s x N = 0 := by
    intro j
    induction j with
    | zero =>
      intro N hN _
      have e : N = 64 := by omega
      rw [e]
      exact h6
    | succ j ih =>
      intro N hN h2
      have h8 := dfc_step hU hx h2
      rw [ih (N + 1) (by omega) (by omega), mul_zero] at h8
      exact (mul_eq_zero.1 h8.symm).resolve_left (hU.pos N).ne'
  rw [bd_eq hU, h7 62 2 (by norm_num) le_rfl, mul_zero]

/-- A zero of the boundary function is an eigenvalue. -/
theorem summable_of_bd (hU : Upper c a U) (hs : a ≤ s) (hx : Weyl c s U x)
    (h : bd c s (x 2) = 0) : Summable fun N => pol c s N ^ 2 := by
  have h2 : dfc c s x 2 = 0 := by
    rw [bd_eq hU] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_pos (hU.pos 0) (hU.pos 1)).ne'
  have h3 : ∀ k, dfc c s x (k + 2) = 0 := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      have h4 := dfc_step hU hx (show 2 ≤ k + 2 by omega)
      rw [ih, mul_zero] at h4
      exact (mul_eq_zero.1 h4).resolve_left (weyl_pos hU hx (by omega)).ne'
  refine summable_of_ratio_norm_eventually_le (r := 1 / 4) (by norm_num)
    (eventually_atTop.2 ⟨64, fun N hN => ?_⟩)
  show ‖pol c s (N + 1) ^ 2‖ ≤ 1 / 4 * ‖pol c s N ^ 2‖
  have h4 : dfc c s x N = 0 := by
    have h5 := h3 (N - 2)
    rwa [show N - 2 + 2 = N by omega] at h5
  have h5 : c N * pol c s (N + 1) = x N * pol c s N := sub_eq_zero.1 h4
  have h6 := congrArg abs h5
  rw [abs_mul, abs_mul, abs_of_pos (hU.pos N), abs_of_nonneg (hx.nonneg N (by omega))] at h6
  have h7 := mul_le_mul_of_nonneg_right (weyl_tail hU hs hx hN) (abs_nonneg (pol c s N))
  have h8 : |pol c s (N + 1)| ≤ 1 / 2 * |pol c s N| := by
    refine le_of_mul_le_mul_left ?_ (hU.pos N)
    rw [h6]
    linarith
  have h9 := pow_le_pow_left₀ (abs_nonneg _) h8 2
  rw [mul_pow, sq_abs, sq_abs] at h9
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  linarith

/-- `x 2` does not increase with `s`. -/
theorem weyl_mono (hU : Upper c a U) {s' : ℝ} {x' : ℕ → ℝ} (hs : a ≤ s) (hss : s < s')
    (hx : Weyl c s U x) (hx' : Weyl c s' U x') : x' 2 ≤ x 2 := by
  by_contra hcon
  -- both denominators are positive
  have hden : ∀ N, 2 ≤ N → 0 < s - x (N + 1) := fun N h2 => by
    have h1 := hx.le (N + 1) (by omega)
    have h3 := hU.lt (N + 1) (by omega)
    linarith
  have h1 : ∀ k, x (k + 2) < x' (k + 2) := by
    intro k
    induction k with
    | zero => exact not_le.1 hcon
    | succ k ih =>
      by_contra h
      have h3 : x' (k + 2 + 1) ≤ x (k + 2 + 1) := not_lt.1 h
      have h4 := hx.eq (k + 2) (by omega)
      have h5 := hx'.eq (k + 2) (by omega)
      have h6 := mul_lt_mul_of_pos_right ih (hden (k + 2) (by omega))
      have h7 := mul_le_mul_of_nonneg_left
        (show s - x (k + 2 + 1) ≤ s' - x' (k + 2 + 1) by linarith) (hx'.nonneg (k + 2) (by omega))
      linarith
  have h2 : ∀ N, 64 ≤ N → x' N - x N ≤ 1 / 2 * (x' (N + 1) - x (N + 1)) := by
    intro N hN
    have h3 := hx.eq N (by omega)
    have h4 := hx'.eq N (by omega)
    have h5 := (hx.le (N + 1) (by omega)).trans (hU.tail (N + 1) (by omega))
    have h6 := (hx'.le (N + 1) (by omega)).trans (hU.tail (N + 1) (by omega))
    have h7 := hU.nine
    have h8 : x N < x' N := by
      have := h1 (N - 2)
      rwa [show N - 2 + 2 = N by omega] at this
    have h9 : x (N + 1) < x' (N + 1) := by
      have := h1 (N - 1)
      rwa [show N - 1 + 2 = N + 1 by omega] at this
    have h10 : c N ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (hU.pos N).le (hU.small N hN) 2
      linarith
    have hC : 0 ≤ c N ^ 2 := sq_nonneg _
    generalize x N = p at h3 h8 ⊢
    generalize x' N = p' at h4 h8 ⊢
    generalize x (N + 1) = q at h3 h5 h9 ⊢
    generalize x' (N + 1) = q' at h4 h6 h9 ⊢
    generalize c N ^ 2 = C at h3 h4 h10 hC
    have hA : 1 ≤ s - q := by linarith
    have hA' : 1 ≤ s' - q' := by linarith
    have h11 : (p' - p) * ((s - q) * (s' - q')) = C * ((s - q) - (s' - q')) := by
      linear_combination (s - q) * h4 - (s' - q') * h3
    have h12 : 1 ≤ (s - q) * (s' - q') := one_le_mul_of_one_le_of_one_le hA hA'
    have h13 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ p' - p by linarith)
    have h14 : C * ((s - q) - (s' - q')) ≤ C * (q' - q) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    have h15 : C * (q' - q) ≤ 1 / 4 * (q' - q) :=
      mul_le_mul_of_nonneg_right h10 (by linarith)
    linarith
  have h3 : ∀ k, x' 64 - x 64 ≤ (1 / 2) ^ k * (x' (64 + k) - x (64 + k)) := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      have h4 := mul_le_mul_of_nonneg_left (h2 (64 + k) (by omega))
        (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
      show x' 64 - x 64 ≤ (1 / 2) ^ (k + 1) * (x' (64 + k + 1) - x (64 + k + 1))
      rw [pow_succ, mul_assoc]
      exact ih.trans h4
  have h4 : 0 < x' 64 - x 64 := sub_pos.2 (h1 62)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h4 (show (1 / 2 : ℝ) < 1 by norm_num)
  have h5 := h3 k
  have h6 := (hx'.le (64 + k) (by omega)).trans (hU.tail (64 + k) (by omega))
  have h7 := hx.nonneg (64 + k) (by omega)
  have h8 : (1 / 2 : ℝ) ^ k * (x' (64 + k) - x (64 + k)) ≤ (1 / 2) ^ k * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end weyl

/-! ### The three statements used for `C_30`, `C_31`, `C_32` -/

/-- The zero of the boundary function increases with `s`. -/
theorem bd_strict {c₀ c₁ s s' x x' : ℝ} (hs : 0 < s) (hss : s < s') (h0 : s' ^ 2 < c₀) (h1 : 0 < c₁)
    (h2 : (x - s) * (c₀ - s ^ 2) - s * c₁ = 0) (h3 : (x' - s') * (c₀ - s' ^ 2) - s' * c₁ = 0) :
    x < x' := by
  by_contra h
  have h4 : x' ≤ x := not_lt.1 h
  have h5 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le hss.le 2
  have h6 : 0 < s' * c₁ := mul_pos (hs.trans hss) h1
  have h7 : 0 < x' - s' := by
    by_contra h8
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h8) (show 0 ≤ c₀ - s' ^ 2 by linarith)
    linarith
  have h8 : (x' - s') * (c₀ - s' ^ 2) ≤ (x - s) * (c₀ - s ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h9 : s * c₁ < s' * c₁ := mul_lt_mul_of_pos_right hss h1
  linarith

/-- **One simple eigenvalue** in `[a, b]`: an upper solution `U` at `a`, a lower solution `L` at `a` and an upper
solution `V` at `b` on the sites `2 … 64`, with opposite signs of the boundary function. -/
theorem unique_eigenvalue (hU : Upper c a U) (hab : a ≤ b) (hb0 : b ^ 2 < c 0 ^ 2)
    {L V : ℕ → ℝ} (hL0 : L 64 ≤ 0)
    (hL : ∀ N, 2 ≤ N → N < 64 → 0 ≤ L N ∧ L N * (a - L (N + 1)) ≤ c N ^ 2)
    (hLb : 0 ≤ bd c a (L 2)) (hV0 : 1 / 8 ≤ V 64)
    (hV : ∀ N, 2 ≤ N → N < 64 → 0 ≤ V N ∧ V (N + 1) < b ∧ c N ^ 2 ≤ V N * (b - V (N + 1)))
    (hVb : bd c b (V 2) ≤ 0) :
    ∃! s, s ∈ Icc a b ∧ ∃ f, IsEigenvector c s f := by
  have ha : 0 < a := by have := hU.nine; linarith
  have hsq : ∀ s ∈ Icc a b, 0 < c 0 ^ 2 - s ^ 2 := fun s hs => by
    have := pow_le_pow_left₀ (ha.le.trans hs.1) hs.2 2
    linarith
  have h1 : ∀ K, 64 ≤ K → 0 ≤ bd c a (tr c K a 2) := fun K hK => by
    have h2 : L 2 ≤ tr c K a 2 := lower_le (x := fun N => tr c K a N) hU.pos
      (hL0.trans (tr_mem hU le_rfl K _ 64 rfl (by norm_num)).1) hL
      (fun N h2 h3 => ⟨(tr_mem hU le_rfl K _ N rfl h2).1,
        tr_mul hU le_rfl h2 (by omega)⟩) 62 2 (by norm_num) le_rfl
    have h3 := mul_le_mul_of_nonneg_right (show L 2 - a ≤ tr c K a 2 - a by linarith)
      (hsq a ⟨le_rfl, hab⟩).le
    unfold bd at hLb ⊢
    linarith
  have h2 : ∀ K, 64 ≤ K → bd c b (tr c K b 2) ≤ 0 := fun K hK => by
    have h2 : tr c K b 2 ≤ V 2 := upper_le (x := fun N => tr c K b N) (V := V)
      (((tr_mem hU hab K _ 64 rfl (by norm_num)).2.trans (hU.tail 64 le_rfl)).trans hV0) hV
      (fun N h2 h3 => tr_mul hU hab h2 (by omega)) 62 2 (by norm_num) le_rfl
    have h3 := mul_le_mul_of_nonneg_right (show tr c K b 2 - b ≤ V 2 - b by linarith)
      (hsq b ⟨hab, le_rfl⟩).le
    unfold bd at hVb ⊢
    linarith
  -- two eigenvalues cannot be different
  have key : ∀ s s', s ∈ Icc a b → s' ∈ Icc a b → (∃ f, IsEigenvector c s f) →
      (∃ f, IsEigenvector c s' f) → ¬ s < s' := by
    intro s s' hs hs' hf hf' hss
    obtain ⟨x, hx⟩ := weyl_exists hU hs.1
    obtain ⟨x', hx'⟩ := weyl_exists hU hs'.1
    have h3 := bd_of_summable hU hs.1 hx ((eigenvalue_iff hU.pos).1 hf)
    have h4 := bd_of_summable hU hs'.1 hx' ((eigenvalue_iff hU.pos).1 hf')
    have h5 := weyl_mono hU hs.1 hss hx hx'
    have h6 := hsq s' hs'
    unfold bd at h3 h4
    exact absurd h5 (not_le.2 (bd_strict (lt_of_lt_of_le ha hs.1) hss (by linarith)
      (pow_pos (hU.pos 1) 2) h3 h4))
  obtain ⟨s, hs, x, hx, h3⟩ := weyl_root hU hab h1 h2
  have hf := (eigenvalue_iff hU.pos).2 (summable_of_bd hU hs.1 hx h3)
  refine ⟨s, ⟨hs, hf⟩, fun s' hs' => ?_⟩
  rcases lt_trichotomy s' s with h | h | h
  · exact absurd h (key s' s hs'.1 hs hs'.2 hf)
  · exact h
  · exact absurd h (key s s' hs hs'.1 hf hs'.2)

/-- **No eigenvalue** in `[a, b]`: the upper solution at `a` satisfies `U 2 ≤ a`. -/
theorem no_eigenvalue_low (hU : Upper c a U) (hb0 : b ^ 2 < c 0 ^ 2) (h2 : U 2 ≤ a) :
    ∀ s ∈ Icc a b, ¬ ∃ f, IsEigenvector c s f := by
  intro s hs hf
  have ha : 0 < a := by have := hU.nine; linarith
  obtain ⟨x, hx⟩ := weyl_exists hU hs.1
  have h3 := bd_of_summable hU hs.1 hx ((eigenvalue_iff hU.pos).1 hf)
  have h4 := hx.le 2 le_rfl
  have h5 := pow_le_pow_left₀ (ha.le.trans hs.1) hs.2 2
  have h6 : 0 < s * c 1 ^ 2 := mul_pos (lt_of_lt_of_le ha hs.1) (pow_pos (hU.pos 1) 2)
  have h7 := mul_nonpos_of_nonpos_of_nonneg (show x 2 - s ≤ 0 by linarith [hs.1])
    (show 0 ≤ c 0 ^ 2 - s ^ 2 by linarith)
  unfold bd at h3
  linarith

/-- **No eigenvalue** in `[a, b]`: a lower solution at `b` with `(L 2 - b) (c₀^2 - b^2) > b c₁^2`. -/
theorem no_eigenvalue_high (hU : Upper c a U) (hb0 : b ^ 2 < c 0 ^ 2)
    {L : ℕ → ℝ} (hL0 : L 64 ≤ 0)
    (hL : ∀ N, 2 ≤ N → N < 64 → 0 ≤ L N ∧ L N * (b - L (N + 1)) ≤ c N ^ 2)
    (hLb : b ≤ L 2) (hLc : b * c 1 ^ 2 < (L 2 - b) * (c 0 ^ 2 - b ^ 2)) :
    ∀ s ∈ Icc a b, ¬ ∃ f, IsEigenvector c s f := by
  intro s hs hf
  have ha : 0 < a := by have := hU.nine; linarith
  obtain ⟨x, hx⟩ := weyl_exists hU hs.1
  have h3 := bd_of_summable hU hs.1 hx ((eigenvalue_iff hU.pos).1 hf)
  have h4 : L 2 ≤ x 2 := lower_le (s := s) (L := L) (x := x) hU.pos
    (hL0.trans (hx.nonneg 64 (by norm_num)))
    (fun N h5 h6 => ⟨(hL N h5 h6).1, (mul_le_mul_of_nonneg_left (by linarith [hs.2])
      (hL N h5 h6).1).trans (hL N h5 h6).2⟩)
    (fun N h5 _ => ⟨hx.nonneg N h5, hx.eq N h5⟩) 62 2 (by norm_num) le_rfl
  have h5 := pow_le_pow_left₀ (ha.le.trans hs.1) hs.2 2
  have h6 : s * c 1 ^ 2 ≤ b * c 1 ^ 2 := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)
  have h7 : (L 2 - b) * (c 0 ^ 2 - b ^ 2) ≤ (x 2 - s) * (c 0 ^ 2 - s ^ 2) :=
    mul_le_mul (by linarith [hs.2]) (by linarith) (by linarith) (by linarith [hs.2])
  unfold bd at h3
  linarith

end TU
