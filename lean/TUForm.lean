import Mathlib
/-! The boundary form of a symmetric operator and its deficiency spaces.

`T` is a densely defined symmetric operator on a complex Hilbert space, in the sense of Mathlib's partially
defined linear maps, `T.adjoint` its adjoint. Inner products are linear in the second argument.
The proof does not use von Neumann's decomposition: for `ψ` in the domain of the adjoint and every `x` in the
domain of `T`, `4 Im (ψ, T* ψ) <= |(T* + i) ψ - (T + i) x|^2`. -/
namespace TU

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Solutions of `T* φ = z φ` in weak form: `(T x, φ) = z (x, φ)` for all `x` in the domain of `T`. -/
def defect (T : E →ₗ.[ℂ] E) (z : ℂ) : Submodule ℂ E where
  carrier := {φ | ∀ x : T.domain, inner ℂ (T x) φ = z * inner ℂ (x : E) φ}
  zero_mem' := by
    intro x
    rw [inner_zero_right, inner_zero_right, mul_zero]
  add_mem' := by
    intro a b ha hb x
    rw [inner_add_right, inner_add_right, ha x, hb x, mul_add]
  smul_mem' := by
    intro c a ha x
    rw [inner_smul_right, inner_smul_right, ha x, mul_left_comm]

theorem mem_defect {T : E →ₗ.[ℂ] E} {z : ℂ} {φ : E} :
    φ ∈ defect T z ↔ ∀ x : T.domain, inner ℂ (T x) φ = z * inner ℂ (x : E) φ := Iff.rfl

/-- The range of `T + z`. -/
def rangeShift (T : E →ₗ.[ℂ] E) (z : ℂ) : Submodule ℂ E :=
  LinearMap.range (T.toFun + z • T.domain.subtype)

theorem mem_rangeShift (T : E →ₗ.[ℂ] E) (z : ℂ) (x : T.domain) :
    T x + z • (x : E) ∈ rangeShift T z := ⟨x, rfl⟩

theorem exists_of_mem_rangeShift {T : E →ₗ.[ℂ] E} {z : ℂ} {v : E} (h : v ∈ rangeShift T z) :
    ∃ x : T.domain, v = T x + z • (x : E) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.symm⟩

/-- For purely imaginary `z` the solutions of `T* φ = z φ` are the vectors orthogonal to the range of `T + z`. -/
theorem defect_eq (T : E →ₗ.[ℂ] E) {z : ℂ} (hz : (starRingEnd ℂ) z = -z) :
    defect T z = (rangeShift T z)ᗮ := by
  ext φ
  rw [mem_defect, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    obtain ⟨x, rfl⟩ := exists_of_mem_rangeShift hu
    rw [inner_add_left, inner_smul_left, hz, h x]
    ring
  · intro h x
    have h1 := h _ (mem_rangeShift T z x)
    rw [inner_add_left, inner_smul_left, hz] at h1
    linear_combination h1

theorem isClosed_defect (T : E →ₗ.[ℂ] E) {z : ℂ} (hz : (starRingEnd ℂ) z = -z) :
    IsClosed (defect T z : Set E) := by
  rw [defect_eq T hz]
  exact Submodule.isClosed_orthogonal _

/-- `4 e Im (η, ζ) <= |ζ + e i η|^2` for vectors `η, ζ` and a real number `e`. -/
theorem four_im_le (e : ℝ) (η ζ : E) :
    4 * (e * (inner ℂ η ζ).im) ≤ ‖ζ + ((e : ℂ) * Complex.I) • η‖ ^ 2 := by
  have h1 := norm_add_sq (𝕜 := ℂ) ζ (((e : ℂ) * Complex.I) • η)
  have h2 := norm_sub_sq (𝕜 := ℂ) ζ (((e : ℂ) * Complex.I) • η)
  have h3 : RCLike.re (inner ℂ ζ (((e : ℂ) * Complex.I) • η)) = e * (inner ℂ η ζ).im := by
    rw [inner_smul_right, ← inner_conj_symm ζ η]
    generalize inner ℂ η ζ = w
    show ((e : ℂ) * Complex.I * (starRingEnd ℂ) w).re = e * w.im
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h3] at h1 h2
  have h4 := sq_nonneg ‖ζ - ((e : ℂ) * Complex.I) • η‖
  linarith

variable [CompleteSpace E]

theorem inner_adjoint {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (x : T.domain)
    (ψ : T.adjoint.domain) : inner ℂ (T x) (ψ : E) = inner ℂ (x : E) (T.adjoint ψ) :=
  (LinearPMap.adjoint_isFormalAdjoint hT).symm x ψ

/-- The weak form is the equation for the adjoint. -/
theorem mem_defect_iff {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) {z : ℂ} {φ : E} :
    φ ∈ defect T z ↔ ∃ h : φ ∈ T.adjoint.domain, T.adjoint ⟨φ, h⟩ = z • φ := by
  rw [mem_defect]
  constructor
  · intro h
    have hw : ∀ x : T.domain, inner ℂ (z • φ) (x : E) = inner ℂ φ (T x) := fun x => by
      rw [← inner_conj_symm φ (T x), h x, map_mul, inner_conj_symm, inner_smul_left]
    have hd : φ ∈ T.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists φ ⟨z • φ, hw⟩
    exact ⟨hd, LinearPMap.adjoint_apply_eq hT ⟨φ, hd⟩ hw⟩
  · rintro ⟨hd, h⟩ x
    have h1 := inner_adjoint hT x ⟨φ, hd⟩
    rw [h, inner_smul_right] at h1
    exact h1

/-- The boundary form `B(ψ, ψ') = (ψ, T* ψ') - (T* ψ, ψ')` on the domain of the adjoint. -/
noncomputable def boundaryForm (T : E →ₗ.[ℂ] E) (ψ ψ' : T.adjoint.domain) : ℂ :=
  inner ℂ (ψ : E) (T.adjoint ψ') - inner ℂ (T.adjoint ψ) (ψ' : E)

theorem boundaryForm_self (T : E →ₗ.[ℂ] E) (ψ : T.adjoint.domain) :
    boundaryForm T ψ ψ = ((2 * (inner ℂ (ψ : E) (T.adjoint ψ)).im : ℝ) : ℂ) * Complex.I := by
  rw [boundaryForm, ← inner_conj_symm (T.adjoint ψ) (ψ : E)]
  generalize inner ℂ (ψ : E) (T.adjoint ψ) = w
  rw [Complex.sub_conj]

/-- `-i B(ψ, ψ) = 2 Im (ψ, T* ψ)`, a real number. -/
theorem neg_I_mul_boundaryForm_self (T : E →ₗ.[ℂ] E) (ψ : T.adjoint.domain) :
    -Complex.I * boundaryForm T ψ ψ = ((2 * (inner ℂ (ψ : E) (T.adjoint ψ)).im : ℝ) : ℂ) := by
  rw [boundaryForm_self]
  linear_combination -((2 * (inner ℂ (ψ : E) (T.adjoint ψ)).im : ℝ) : ℂ) * Complex.I_mul_I

theorem boundaryForm_add_right (T : E →ₗ.[ℂ] E) (φ a b : T.adjoint.domain) :
    boundaryForm T φ (a + b) = boundaryForm T φ a + boundaryForm T φ b := by
  simp only [boundaryForm, LinearPMap.map_add, Submodule.coe_add, inner_add_right]
  ring

theorem boundaryForm_smul_right (T : E →ₗ.[ℂ] E) (φ a : T.adjoint.domain) (c : ℂ) :
    boundaryForm T φ (c • a) = c * boundaryForm T φ a := by
  simp only [boundaryForm, LinearPMap.map_smul, Submodule.coe_smul, inner_smul_right]
  ring

theorem boundaryForm_zero_right (T : E →ₗ.[ℂ] E) (φ : T.adjoint.domain) :
    boundaryForm T φ 0 = 0 := by
  have h := boundaryForm_smul_right T φ 0 0
  rwa [zero_smul, zero_mul] at h

theorem boundaryForm_conj (T : E →ₗ.[ℂ] E) (φ a : T.adjoint.domain) :
    boundaryForm T a φ = -(starRingEnd ℂ) (boundaryForm T φ a) := by
  simp only [boundaryForm, map_sub, inner_conj_symm]
  ring

theorem boundaryForm_sum_right (T : E →ₗ.[ℂ] E) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ψ : ι → T.adjoint.domain) (φ : T.adjoint.domain) :
    boundaryForm T φ (∑ i ∈ s, a i • ψ i) = ∑ i ∈ s, a i * boundaryForm T φ (ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, boundaryForm_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, boundaryForm_add_right, boundaryForm_smul_right, ih]

theorem boundaryForm_sum_left (T : E →ₗ.[ℂ] E) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ψ : ι → T.adjoint.domain) (φ : T.adjoint.domain) :
    boundaryForm T (∑ i ∈ s, a i • ψ i) φ
      = ∑ i ∈ s, (starRingEnd ℂ) (a i) * boundaryForm T (ψ i) φ := by
  rw [boundaryForm_conj, boundaryForm_sum_right, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, boundaryForm_conj T φ (ψ i), mul_neg]

/-- Subtracting a vector of the domain of `T` does not change `Im (ψ, T* ψ)`. -/
theorem im_inner_sub {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (hs : T.IsFormalAdjoint T)
    (ψ : T.adjoint.domain) (x : T.domain) :
    (inner ℂ ((ψ : E) - x) (T.adjoint ψ - T x)).im = (inner ℂ (ψ : E) (T.adjoint ψ)).im := by
  have h1 : inner ℂ (x : E) (T.adjoint ψ) = inner ℂ (T x) (ψ : E) := (inner_adjoint hT x ψ).symm
  have h2 : (inner ℂ (x : E) (T x)).im = 0 := by
    have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (x : E) (T x))
    rw [hs x x, Complex.conj_im] at h
    linarith
  have h3 : (inner ℂ (T x) (ψ : E)).im = -(inner ℂ (ψ : E) (T x)).im := by
    rw [← inner_conj_symm (T x) (ψ : E), Complex.conj_im]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1]
  simp only [Complex.sub_im]
  rw [h2, h3]
  ring

/-- The basic inequality. -/
theorem flux_le {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (hs : T.IsFormalAdjoint T)
    (e : ℝ) (ψ : T.adjoint.domain) (x : T.domain) :
    4 * (e * (inner ℂ (ψ : E) (T.adjoint ψ)).im)
      ≤ ‖(T.adjoint ψ + ((e : ℂ) * Complex.I) • (ψ : E))
          - (T x + ((e : ℂ) * Complex.I) • (x : E))‖ ^ 2 := by
  have h := four_im_le e ((ψ : E) - x) (T.adjoint ψ - T x)
  rw [im_inner_sub hT hs ψ x] at h
  have e1 : T.adjoint ψ - T x + ((e : ℂ) * Complex.I) • ((ψ : E) - x)
      = (T.adjoint ψ + ((e : ℂ) * Complex.I) • (ψ : E))
          - (T x + ((e : ℂ) * Complex.I) • (x : E)) := by
    rw [smul_sub]
    abel
  rwa [e1] at h

theorem conj_real_mul_I (e : ℝ) :
    (starRingEnd ℂ) ((e : ℂ) * Complex.I) = -((e : ℂ) * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- If `(T* + e i) ψ` is orthogonal to the solutions of `T* φ = e i φ`, the flux of `ψ` times `e` is not positive. -/
theorem flux_nonpos {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (hs : T.IsFormalAdjoint T)
    (e : ℝ) (ψ : T.adjoint.domain)
    (h : T.adjoint ψ + ((e : ℂ) * Complex.I) • (ψ : E) ∈ (defect T ((e : ℂ) * Complex.I))ᗮ) :
    e * (inner ℂ (ψ : E) (T.adjoint ψ)).im ≤ 0 := by
  by_contra hcon
  have hpos : 0 < 4 * (e * (inner ℂ (ψ : E) (T.adjoint ψ)).im) := by
    have := not_le.1 hcon
    linarith
  rw [defect_eq T (conj_real_mul_I e), Submodule.orthogonal_orthogonal_eq_closure] at h
  have hc : T.adjoint ψ + ((e : ℂ) * Complex.I) • (ψ : E)
      ∈ closure (rangeShift T ((e : ℂ) * Complex.I) : Set E) := h
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hc _ (Real.sqrt_pos.2 hpos)
  obtain ⟨x, rfl⟩ := exists_of_mem_rangeShift hb
  rw [dist_eq_norm] at hdist
  have h1 := flux_le hT hs e ψ x
  have h2 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hpos.le] at h2
  linarith

/-- The linear map `ψ ↦ T* ψ + z ψ` on the domain of the adjoint. -/
noncomputable def shiftMap (T : E →ₗ.[ℂ] E) (z : ℂ) : T.adjoint.domain →ₗ[ℂ] E :=
  T.adjoint.toFun + z • T.adjoint.domain.subtype

theorem shiftMap_apply (T : E →ₗ.[ℂ] E) (z : ℂ) (ψ : T.adjoint.domain) :
    shiftMap T z ψ = T.adjoint ψ + z • (ψ : E) := rfl

/-- If the flux has the sign of `e` on the non-zero vectors of `V`, then `V` embeds linearly into the solutions of
`T* φ = e i φ`. -/
theorem exists_injective {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) (e : ℝ) (V : Submodule ℂ T.adjoint.domain)
    (hV : ∀ ψ ∈ V, ψ ≠ 0 → 0 < e * (inner ℂ (ψ : E) (T.adjoint ψ)).im) :
    ∃ f : V →ₗ[ℂ] defect T ((e : ℂ) * Complex.I), Function.Injective f := by
  haveI : CompleteSpace (defect T ((e : ℂ) * Complex.I)) :=
    (isClosed_defect T (conj_real_mul_I e)).completeSpace_coe
  refine ⟨((defect T ((e : ℂ) * Complex.I)).orthogonalProjectionOnto : E →ₗ[ℂ] _) ∘ₗ
    shiftMap T ((e : ℂ) * Complex.I) ∘ₗ V.subtype, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  by_contra hne
  have h0 : (ψ : T.adjoint.domain) ≠ 0 := fun h => hne (Subtype.ext h)
  have h1 : (defect T ((e : ℂ) * Complex.I)).orthogonalProjectionOnto
      (shiftMap T ((e : ℂ) * Complex.I) (ψ : T.adjoint.domain)) = 0 := hψ
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, shiftMap_apply] at h1
  exact absurd (flux_nonpos hT hs e _ h1) (not_le.2 (hV _ ψ.2 h0))

/-- The dimension of the solutions of `T* φ = e i φ` is at least the dimension of `V`. -/
theorem rank_le_defect {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) (e : ℝ) (V : Submodule ℂ T.adjoint.domain)
    (hV : ∀ ψ ∈ V, ψ ≠ 0 → 0 < e * (inner ℂ (ψ : E) (T.adjoint ψ)).im) :
    Module.rank ℂ V ≤ Module.rank ℂ (defect T ((e : ℂ) * Complex.I)) := by
  obtain ⟨f, hf⟩ := exists_injective hT hs e V hV
  exact LinearMap.rank_le_of_injective f hf

theorem defect_infinite {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) (e : ℝ) (V : Submodule ℂ T.adjoint.domain)
    (hV : ∀ ψ ∈ V, ψ ≠ 0 → 0 < e * (inner ℂ (ψ : E) (T.adjoint ψ)).im)
    (hinf : ¬ FiniteDimensional ℂ V) :
    ¬ FiniteDimensional ℂ (defect T ((e : ℂ) * Complex.I)) := by
  intro hfin
  obtain ⟨f, hf⟩ := exists_injective hT hs e V hV
  exact hinf (FiniteDimensional.of_injective f hf)

omit [CompleteSpace E] in
/-- A graph and its closure have the same adjoint. -/
theorem adjoint_topologicalClosure (g : Submodule ℂ (E × E)) :
    g.topologicalClosure.adjoint = g.adjoint := by
  ext x
  rw [Submodule.mem_adjoint_iff, Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    exact h a b (g.le_topologicalClosure hab)
  · intro h a b hab
    have hcl : IsClosed {p : E × E | inner ℂ p.2 x.1 - inner ℂ p.1 x.2 = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub : (g : Set (E × E)) ⊆ {p : E × E | inner ℂ p.2 x.1 - inner ℂ p.1 x.2 = 0} :=
      fun p hp => h p.1 p.2 hp
    exact closure_minimal hsub hcl hab

theorem isClosable {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (hs : T.IsFormalAdjoint T) :
    T.IsClosable :=
  (LinearPMap.adjoint_isClosed hT).isClosable.leIsClosable (hs.le_adjoint hT)

/-- An operator and its closure have the same adjoint. -/
theorem closure_adjoint {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) : T.closure.adjoint = T.adjoint := by
  have hd : Dense (T.closure.domain : Set E) := hT.mono T.le_closure.1
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,
    ← (isClosable hT hs).graph_closure_eq_closure_graph, adjoint_topologicalClosure,
    LinearPMap.adjoint_graph_eq_graph_adjoint hT]

/-- **Flux criterion.** If the boundary form is not zero, the closure is not self-adjoint. -/
theorem closure_not_selfAdjoint {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) (ψ ψ' : T.adjoint.domain) (h : boundaryForm T ψ ψ' ≠ 0) :
    ¬ IsSelfAdjoint T.closure := by
  intro hsa
  have hd : Dense (T.closure.domain : Set E) := hT.mono T.le_closure.1
  have hc : T.closure.adjoint = T.closure := LinearPMap.isSelfAdjoint_def.1 hsa
  have e1 : T.adjoint = T.closure := (closure_adjoint hT hs).symm.trans hc
  have hf : T.adjoint.IsFormalAdjoint T.adjoint := by
    have h1 := LinearPMap.adjoint_isFormalAdjoint hd
    rwa [hc, ← e1] at h1
  exact h (by rw [boundaryForm, hf ψ ψ', sub_self])

/-- **Infinite deficiency index.** Vectors `ψ i`, `i` in an infinite set, with `B(ψ i, ψ j) = c i * i` for `i = j` and
zero otherwise, all `c i` of the sign of `e`: they are independent and `T* φ = e i φ` has infinitely many
independent solutions. -/
theorem defect_infinite_of_diagonal {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) (e : ℝ) {ι : Type*} [Infinite ι] (ψ : ι → T.adjoint.domain)
    (c : ι → ℝ) (hc : ∀ i, 0 < e * c i)
    (hdiag : ∀ i, boundaryForm T (ψ i) (ψ i) = (c i : ℂ) * Complex.I)
    (hoff : ∀ i j, i ≠ j → boundaryForm T (ψ i) (ψ j) = 0) :
    LinearIndependent ℂ ψ ∧ ¬ FiniteDimensional ℂ (defect T ((e : ℂ) * Complex.I)) := by
  classical
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have := hc i
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  -- the form of `ψ i` with a combination picks out the coefficient
  have hpick : ∀ (s : Finset ι) (a : ι → ℂ), ∀ i ∈ s,
      boundaryForm T (ψ i) (∑ j ∈ s, a j • ψ j) = a i * ((c i : ℂ) * Complex.I) := by
    intro s a i hi
    rw [boundaryForm_sum_right, Finset.sum_eq_single_of_mem i hi, hdiag]
    intro j _ hj
    rw [hoff i j (Ne.symm hj), mul_zero]
  have hli : LinearIndependent ℂ ψ := by
    rw [linearIndependent_iff']
    intro s a hsum i hi
    have h1 := hpick s a i hi
    rw [hsum, boundaryForm_zero_right] at h1
    have h2 : (c i : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hc0 i)) Complex.I_ne_zero
    exact (mul_eq_zero.1 h1.symm).resolve_right h2
  refine ⟨hli, defect_infinite hT hs e (Submodule.span ℂ (Set.range ψ)) ?_ ?_⟩
  · intro v hv hv0
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
    rw [Finsupp.sum] at hv0 ⊢
    have h1 : boundaryForm T (∑ i ∈ a.support, a i • ψ i) (∑ i ∈ a.support, a i • ψ i)
        = ((∑ i ∈ a.support, ‖a i‖ ^ 2 * c i : ℝ) : ℂ) * Complex.I := by
      rw [boundaryForm_sum_left, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hpick a.support a i hi]
      have h2 : (starRingEnd ℂ) (a i) * a i = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [← mul_assoc, h2]
      push_cast
      ring
    rw [boundaryForm_self] at h1
    have h3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
    have h4 : 0 < ∑ i ∈ a.support, e * (‖a i‖ ^ 2 * c i) := by
      apply Finset.sum_pos
      · intro i hi
        have h5 : 0 < ‖a i‖ ^ 2 := pow_pos (norm_pos_iff.2 (Finsupp.mem_support_iff.1 hi)) 2
        calc 0 < ‖a i‖ ^ 2 * (e * c i) := mul_pos h5 (hc i)
          _ = e * (‖a i‖ ^ 2 * c i) := by ring
      · rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hv0 (by rw [he, Finset.sum_empty])
    rw [← Finset.mul_sum, ← h3] at h4
    linarith
  · intro hfin
    have h1 : LinearIndependent ℂ
        (fun i => (⟨ψ i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span ℂ (Set.range ψ))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range ψ)).subtype hli
    exact Module.Finite.not_linearIndependent_of_infinite _ h1

end

end TU
