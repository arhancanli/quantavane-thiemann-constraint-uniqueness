import TUExchange
import TUEigen
/-! The main statements with all hypotheses written out. The proofs are in the other files.
"The paper" is A. Canli, "The symmetric Hamiltonian constraint of loop quantum gravity is not essentially self-adjoint: vertices of
valence three", version 2.1. The numbers of theorems and formulas quoted here are the same in versions 1.0 and 2.0.
The expansion of the operator, the fixed ray, the construction of the vectors and the passage to the full space are NOT formalised, so these files do not prove the theorem of the paper. -/
namespace TUStatements

section form
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The space `defect T z` is the space of the solutions of `T* φ = z φ`. -/
theorem defect_iff (T : E →ₗ.[ℂ] E) (hT : Dense (T.domain : Set E)) (z : ℂ) (φ : E) :
    φ ∈ TU.defect T z ↔ ∃ h : φ ∈ T.adjoint.domain, T.adjoint ⟨φ, h⟩ = z • φ :=
  TU.mem_defect_iff hT

/-- **Flux criterion.** `T` is densely defined and symmetric. If `(ψ, T* ψ') - (T* ψ, ψ')` is not zero for one pair of vectors in the
domain of the adjoint, then `T` is closable and its closure is not self-adjoint. -/
theorem flux_criterion (T : E →ₗ.[ℂ] E) (hT : Dense (T.domain : Set E))
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y))
    (ψ ψ' : T.adjoint.domain)
    (h : inner ℂ (ψ : E) (T.adjoint ψ') - inner ℂ (T.adjoint ψ) (ψ' : E) ≠ 0) :
    T.IsClosable ∧ ¬ IsSelfAdjoint T.closure :=
  ⟨TU.isClosable hT hs, TU.closure_not_selfAdjoint hT hs ψ ψ' h⟩

/-- **Lemma 14 of the paper, first half.** If `-i B(ψ, ψ) > 0` for the non-zero vectors of a subspace of infinite dimension of the domain of
the adjoint, `B(ψ, ψ') = (ψ, T* ψ') - (T* ψ, ψ')`, then `T* φ = i φ` has a solution space of infinite dimension. -/
theorem definite_form_pos (T : E →ₗ.[ℂ] E) (hT : Dense (T.domain : Set E))
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y))
    (V : Submodule ℂ T.adjoint.domain) (hinf : ¬ FiniteDimensional ℂ V)
    (hV : ∀ ψ ∈ V, ψ ≠ 0 →
      0 < (-Complex.I * (inner ℂ (ψ : E) (T.adjoint ψ) - inner ℂ (T.adjoint ψ) (ψ : E))).re) :
    ¬ FiniteDimensional ℂ (TU.defect T Complex.I) := by
  have h := TU.defect_infinite hT hs 1 V (fun ψ h1 h2 => by
    have h3 : 0 < (-Complex.I * TU.boundaryForm T ψ ψ).re := hV ψ h1 h2
    rw [TU.neg_I_mul_boundaryForm_self, Complex.ofReal_re] at h3
    linarith) hinf
  rwa [Complex.ofReal_one, one_mul] at h

/-- **Lemma 14, second half**: the other sign and `T* φ = -i φ`. -/
theorem definite_form_neg (T : E →ₗ.[ℂ] E) (hT : Dense (T.domain : Set E))
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y))
    (V : Submodule ℂ T.adjoint.domain) (hinf : ¬ FiniteDimensional ℂ V)
    (hV : ∀ ψ ∈ V, ψ ≠ 0 →
      (-Complex.I * (inner ℂ (ψ : E) (T.adjoint ψ) - inner ℂ (T.adjoint ψ) (ψ : E))).re < 0) :
    ¬ FiniteDimensional ℂ (TU.defect T (-Complex.I)) := by
  have h := TU.defect_infinite hT hs (-1) V (fun ψ h1 h2 => by
    have h3 : (-Complex.I * TU.boundaryForm T ψ ψ).re < 0 := hV ψ h1 h2
    rw [TU.neg_I_mul_boundaryForm_self, Complex.ofReal_re] at h3
    linarith) hinf
  rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h

/-- The dimension of the solutions of `T* φ = i φ` is at least the dimension of such a subspace. -/
theorem definite_form_rank (T : E →ₗ.[ℂ] E) (hT : Dense (T.domain : Set E))
    (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y))
    (V : Submodule ℂ T.adjoint.domain)
    (hV : ∀ ψ ∈ V, ψ ≠ 0 →
      0 < (-Complex.I * (inner ℂ (ψ : E) (T.adjoint ψ) - inner ℂ (T.adjoint ψ) (ψ : E))).re) :
    Module.rank ℂ V ≤ Module.rank ℂ (TU.defect T Complex.I) := by
  have h := TU.rank_le_defect hT hs 1 V (fun ψ h1 h2 => by
    have h3 : 0 < (-Complex.I * TU.boundaryForm T ψ ψ).re := hV ψ h1 h2
    rw [TU.neg_I_mul_boundaryForm_self, Complex.ofReal_re] at h3
    linarith)
  rwa [Complex.ofReal_one, one_mul] at h

end form

section blocks
variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]

/-- **Flux criterion for blocks.** `S.op` is the symmetric operator with the blocks `S.A m n` on the finite sums in the Hilbert sum of the
`G i`; `S.formal ψ` is the formal image of a family. If `ψ, ψ'` and their formal images are square summable and the flux through finite
cut-offs, `Σ_m (ψ_m, Σ_n (χ m - χ n) A m n ψ'_n)`, has a limit that is not zero, the closure of `S.op` is not self-adjoint. -/
theorem blocks_flux_criterion (S : TU.Blocks ι G) (χ : ℕ → ι → ℝ) (s : ℕ → Finset ι)
    (hχ : TU.CutOff χ s) (ψ ψ' : lp G 2) (hψ : Memℓp (S.formal ψ) 2) (hψ' : Memℓp (S.formal ψ') 2)
    (L : ℂ) (hL : L ≠ 0)
    (hlim : Filter.Tendsto (fun R => S.flux (χ R) (s R) ψ ψ') Filter.atTop (nhds L)) :
    Dense (S.op.domain : Set (lp G 2)) ∧ S.op.IsClosable ∧ ¬ IsSelfAdjoint S.op.closure :=
  ⟨S.dense_domain, S.flux_criterion hχ ψ ψ' hψ hψ' L hL hlim⟩

/-- **Infinitely many independent streams of one sign, and an exchange symmetry.** If the limits of the flux of infinitely many such families
are `c a * i` for `a = b` and zero for `a ≠ b`, with `c a > 0`, then `T* φ = i φ` has infinitely many independent solutions. If moreover a
unitary map takes `T` to `-T`, the same holds for `T* φ = -i φ`. -/
theorem blocks_infinite_indices (S : TU.Blocks ι G) (χ : ℕ → ι → ℝ) (s : ℕ → Finset ι)
    (hχ : TU.CutOff χ s) {κ : Type*} [Infinite κ] (ψ : κ → lp G 2)
    (hψ : ∀ a, Memℓp (S.formal (ψ a)) 2) (c : κ → ℝ) (hc : ∀ a, 0 < c a)
    (hdiag : ∀ a, Filter.Tendsto (fun R => S.flux (χ R) (s R) (ψ a) (ψ a)) Filter.atTop
      (nhds ((c a : ℂ) * Complex.I)))
    (hoff : ∀ a b, a ≠ b →
      Filter.Tendsto (fun R => S.flux (χ R) (s R) (ψ a) (ψ b)) Filter.atTop (nhds 0)) :
    LinearIndependent ℂ ψ ∧ ¬ FiniteDimensional ℂ (TU.defect S.op Complex.I) ∧
      ((∃ U : lp G 2 ≃ₗᵢ[ℂ] lp G 2, ∀ x : S.op.domain, ∃ y : S.op.domain,
          U (y : lp G 2) = x ∧ S.op x = -U (S.op y)) →
        ¬ FiniteDimensional ℂ (TU.defect S.op (-Complex.I))) := by
  have h := S.flux_infinite hχ 1 ψ hψ c (fun a => by rw [one_mul]; exact hc a) hdiag hoff
  rw [Complex.ofReal_one, one_mul] at h
  exact ⟨h.1, h.2, fun ⟨U, hU⟩ => TU.exchange_infinite U hU h.2⟩

end blocks

/-- Formula (23) of the paper, `d_N > 0`, and **Lemma 6(a)** with an explicit constant `C = 3^(1/2) 2^(1/4)/64`. -/
theorem d_bounds (N : ℕ) :
    TU.d N = (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * (N : ℝ) + 1) ^ (1 / 2 : ℝ)
        * (((N : ℝ) + 1) ^ (1 / 4 : ℝ) - (N : ℝ) ^ (1 / 4 : ℝ)) ^ 3
      ∧ 0 < TU.d N
      ∧ (2 : ℝ) ^ (1 / 4 : ℝ) / 64 * ((N : ℝ) + 1) ^ (-(7 / 4) : ℝ) ≤ TU.d N
      ∧ (1 ≤ N → TU.d N ≤ √3 * (2 : ℝ) ^ (1 / 4 : ℝ) / 64 * (N : ℝ) ^ (-(7 / 4) : ℝ)) :=
  ⟨rfl, TU.d_pos N, TU.d_lower N, fun h => TU.d_upper h⟩

/-- The entries of the Jacobi matrix `C_M`, formula (41) of the paper with (39): `o_N = 2^(3/4) |β_N|`. This is the definition written out. -/
theorem c_formula (M N : ℕ) : TU.c M N = (2 : ℝ) ^ (3 / 4 : ℝ) * |TU.beta N|
    * ((N : ℝ) + M + 1) ^ (1 / 2 : ℝ) / (TU.d N * TU.d (N + 1)) ^ (1 / 2 : ℝ) := rfl

/-- **Lemma 6(b)**: `0 < c_N(M) ≤ 0.3421` for `N ≥ 64`, `M ≤ 47`, and `c_N(M) → 1/4` for fixed `M`. -/
theorem c_bounds (M : ℕ) : (M ≤ 47 → ∀ N, 64 ≤ N → 0 < TU.c M N ∧ TU.c M N ≤ 3421 / 10000)
    ∧ Filter.Tendsto (fun N => TU.c M N) Filter.atTop (nhds (1 / 4)) :=
  ⟨fun hM _ hN => TU.c_tail hN hM, TU.c_tendsto M⟩

/-- **Proposition 7, existence and uniqueness.** `C_31` has exactly one eigenvalue `s` with `|s - 1.1603562706| ≤ 10^(-9)`. An eigenvector is a
non-zero square summable complex sequence `f` with `c_0 f_1 = s f_0`, `c_N f_N + c_{N+1} f_{N+2} = s f_{N+1}`. -/
theorem C31_eigenvalue : ∃! s : ℝ, |s - 11603562706 / 10 ^ 10| ≤ 1 / 10 ^ 9 ∧
    ∃ f : ℕ → ℂ, f ≠ 0 ∧ (Summable fun N => ‖f N‖ ^ 2) ∧ (TU.c 31 0 : ℂ) * f 1 = s * f 0 ∧
      ∀ N, (TU.c 31 N : ℂ) * f N + (TU.c 31 (N + 1) : ℂ) * f (N + 2) = s * f (N + 1) := by
  obtain ⟨s, ⟨hs, hf⟩, hu⟩ := TU.C31
  rw [TU.a31_real, TU.b31_real] at hs
  refine ⟨s, ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, hf⟩, fun s' hs' => hu s' ⟨?_, hs'.2⟩⟩
  have h := abs_le.1 hs'.1
  rw [TU.a31_real, TU.b31_real]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Proposition 7, simplicity.** Two eigenvectors for the same number are proportional. -/
theorem C_simple (M : ℕ) (hM : M ≤ 47) (s : ℝ) (f g : ℕ → ℂ) (hf : TU.IsEigenvector (TU.c M) s f)
    (hg : TU.IsEigenvector (TU.c M) s g) : ∃ k : ℂ, ∀ N, g N = k * f N := by
  have h1 := TU.eigenvector_eq (TU.c_pos hM) hf
  have h2 := TU.eigenvector_eq (TU.c_pos hM) hg
  have h0 : f 0 ≠ 0 := fun h => hf.1 (funext fun N =>
    (h1 N).trans ((congrArg (fun q : ℂ => q * (TU.pol (TU.c M) s N : ℂ)) h).trans (zero_mul _)))
  have h3 : g 0 / f 0 * f 0 = g 0 := div_mul_cancel₀ _ h0
  refine ⟨g 0 / f 0, fun N => ?_⟩
  calc g N = g 0 * (TU.pol (TU.c M) s N : ℂ) := h2 N
    _ = g 0 / f 0 * f 0 * (TU.pol (TU.c M) s N : ℂ) := by rw [h3]
    _ = g 0 / f 0 * (f 0 * (TU.pol (TU.c M) s N : ℂ)) := mul_assoc _ _ _
    _ = g 0 / f 0 * f N := by rw [← h1 N]

/-- **Proposition 7, the neighbours.** `C_30` and `C_32` have no eigenvalue at a distance `≤ 10^(-6)` from a number `s₀` with
`|s₀ - 1.1603562706| ≤ 10^(-9)`, in particular none from the eigenvalue of `C_31`. -/
theorem C30_C32_gap (s₀ s : ℝ) (h₀ : |s₀ - 11603562706 / 10 ^ 10| ≤ 1 / 10 ^ 9)
    (h : |s - s₀| ≤ 1 / 10 ^ 6) :
    (¬ ∃ f, TU.IsEigenvector (TU.c 30) s f) ∧ ¬ ∃ f, TU.IsEigenvector (TU.c 32) s f := by
  have k₀ := abs_le.1 h₀
  have k := abs_le.1 h
  have hs : s ∈ Set.Icc ((TU.a30 : ℝ) / TU.S) ((TU.b30 : ℝ) / TU.S) := by
    rw [TU.a30_real, TU.b30_real]
    exact ⟨by linarith [k.1, k₀.1], by linarith [k.2, k₀.2]⟩
  exact ⟨TU.C30 s hs, TU.C32 s hs⟩

end TUStatements
