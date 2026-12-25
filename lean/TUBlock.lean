import TUForm
/-! Symmetric block operators on a Hilbert sum.

`lp G 2` is the Hilbert sum of the complex Hilbert spaces `G i`, `i` in any index set `ι` (in the paper: a triple
of spins with its finitely many states). The operator is given by blocks `A m n : G n → G m`, each index is
connected with finitely many others, and the domain consists of the finite sums. On arbitrary families the same
blocks act formally. If a square summable family has a square summable formal image, it lies in the domain
of the adjoint, and the boundary form of two such families is the limit of the commutators with cut-offs. -/
open Filter Topology
namespace TU

section

/-- Symmetric blocks; `nbr n` contains all `m` with a non-zero block from `n` to `m`. -/
structure Blocks (ι : Type*) (G : ι → Type*) [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] where
  /-- the block from `G n` to `G m` -/
  A : ∀ m n, G n →ₗ[ℂ] G m
  /-- the indices connected with a given one -/
  nbr : ι → Finset ι
  symm : ∀ m n (x : G n) (y : G m), inner ℂ (A m n x) y = inner ℂ x (A n m y)
  far : ∀ m n, m ∉ nbr n → A m n = 0

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] (S : Blocks ι G)

theorem Blocks.far' {m n : ι} (h : n ∉ S.nbr m) : S.A m n = 0 := by
  ext x
  have h1 := S.symm m n x (S.A m n x)
  rw [S.far n m h, LinearMap.zero_apply, inner_zero_right] at h1
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.1 h1

/-- The formal action of the blocks on an arbitrary family. -/
def Blocks.formal (ψ : ∀ i, G i) : ∀ i, G i := fun m => ∑ n ∈ S.nbr m, S.A m n (ψ n)

theorem Blocks.formal_add (a b : ∀ i, G i) : S.formal (a + b) = S.formal a + S.formal b := by
  funext m
  simp only [Blocks.formal, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem Blocks.formal_smul (c : ℂ) (a : ∀ i, G i) : S.formal (c • a) = c • S.formal a := by
  funext m
  simp only [Blocks.formal, Pi.smul_apply, map_smul, Finset.smul_sum]

variable [DecidableEq ι]

/-- The indices reached from `s`. -/
def Blocks.reach (s : Finset ι) : Finset ι := s.biUnion S.nbr

theorem Blocks.formal_eq_sum (s : Finset ι) (f : ∀ i, G i) (hf : ∀ i, i ∉ s → f i = 0) (m : ι) :
    S.formal f m = ∑ n ∈ s, S.A m n (f n) := by
  have h1 : ∑ n ∈ S.nbr m, S.A m n (f n) = ∑ n ∈ S.nbr m ∪ s, S.A m n (f n) :=
    Finset.sum_subset Finset.subset_union_left fun n _ hn => by
      rw [S.far' hn, LinearMap.zero_apply]
  have h2 : ∑ n ∈ s, S.A m n (f n) = ∑ n ∈ S.nbr m ∪ s, S.A m n (f n) :=
    Finset.sum_subset Finset.subset_union_right fun n _ hn => by
      rw [hf n hn, map_zero]
  rw [Blocks.formal, h1, h2]

theorem Blocks.formal_zero_of_notMem (s : Finset ι) (f : ∀ i, G i) (hf : ∀ i, i ∉ s → f i = 0)
    {m : ι} (hm : m ∉ S.reach s) : S.formal f m = 0 := by
  rw [S.formal_eq_sum s f hf m]
  refine Finset.sum_eq_zero fun n hn => ?_
  have h : m ∉ S.nbr n := fun h => hm (Finset.mem_biUnion.2 ⟨n, hn, h⟩)
  rw [S.far m n h, LinearMap.zero_apply]

/-- Symmetry of the blocks for a family with finite support against an arbitrary family. -/
theorem Blocks.formal_symm (s t : Finset ι) (ht : S.reach s ⊆ t) (f ψ : ∀ i, G i)
    (hf : ∀ i, i ∉ s → f i = 0) :
    ∑ m ∈ t, inner ℂ (S.formal f m) (ψ m) = ∑ n ∈ s, inner ℂ (f n) (S.formal ψ n) := by
  have h1 : ∀ m, inner ℂ (S.formal f m) (ψ m) = ∑ n ∈ s, inner ℂ (f n) (S.A n m (ψ m)) := fun m => by
    rw [S.formal_eq_sum s f hf m, sum_inner]
    exact Finset.sum_congr rfl fun n _ => S.symm m n (f n) (ψ m)
  have h2 : ∀ n ∈ s, inner ℂ (f n) (S.formal ψ n) = ∑ m ∈ t, inner ℂ (f n) (S.A n m (ψ m)) := by
    intro n hn
    rw [Blocks.formal, inner_sum]
    refine Finset.sum_subset (fun m hm => ht (Finset.mem_biUnion.2 ⟨n, hn, hm⟩)) fun m _ hm => ?_
    rw [S.far' hm, LinearMap.zero_apply, inner_zero_right]
  rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
  exact (Finset.sum_congr rfl h2).symm

/-! ### The operator on the finite sums -/

variable (ι G) in
/-- The finite sums: elements of the Hilbert sum with finitely many non-zero components. -/
def finSums : Submodule ℂ (lp G 2) where
  carrier := {f | ∃ s : Finset ι, ∀ i, i ∉ s → f i = 0}
  zero_mem' := ⟨∅, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun i hi => ?_⟩
    rw [Finset.mem_union, not_or] at hi
    rw [lp.coeFn_add, Pi.add_apply, hs i hi.1, ht i hi.2, add_zero]
  smul_mem' := by
    rintro c a ⟨s, hs⟩
    refine ⟨s, fun i hi => ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, hs i hi, smul_zero]

theorem exists_support (f : finSums ι G) :
    ∃ s : Finset ι, ∀ i, i ∉ s → (f : lp G 2) i = 0 := f.2

theorem memℓp_of_finset (f : ∀ i, G i) (s : Finset ι) (hf : ∀ i, i ∉ s → f i = 0) :
    Memℓp f 2 := by
  refine (memℓp_zero (s.finite_toSet.subset fun i hi => ?_)).of_exponent_ge zero_le
  by_contra h
  exact hi (hf i h)

theorem Blocks.memℓp_formal (f : finSums ι G) : Memℓp (S.formal (f : lp G 2)) 2 := by
  obtain ⟨s, hs⟩ := exists_support f
  exact memℓp_of_finset _ (S.reach s) fun m hm => S.formal_zero_of_notMem s _ hs hm

/-- The operator with the blocks `A` on the finite sums. -/
def Blocks.op : lp G 2 →ₗ.[ℂ] lp G 2 where
  domain := finSums ι G
  toFun :=
    { toFun := fun f => ⟨S.formal (f : lp G 2), S.memℓp_formal f⟩
      map_add' := fun a b => by
        apply lp.ext
        show S.formal (((a + b : finSums ι G) : lp G 2) : ∀ i, G i) = _
        rw [Submodule.coe_add, lp.coeFn_add, S.formal_add]
        rfl
      map_smul' := fun c a => by
        apply lp.ext
        show S.formal (((c • a : finSums ι G) : lp G 2) : ∀ i, G i) = _
        rw [Submodule.coe_smul, lp.coeFn_smul, S.formal_smul]
        rfl }

theorem Blocks.op_apply (f : S.op.domain) (m : ι) :
    (S.op f : lp G 2) m = S.formal (f : lp G 2) m := rfl

omit [DecidableEq ι] in
theorem inner_eq_sum (f g : lp G 2) (s : Finset ι) (hf : ∀ i, i ∉ s → f i = 0) :
    inner ℂ f g = ∑ i ∈ s, inner ℂ (f i) (g i) := by
  rw [lp.inner_eq_tsum]
  refine tsum_eq_sum fun i hi => ?_
  rw [hf i hi, inner_zero_left]

/-- `(T f, ψ) = (f, A ψ)` for finite sums `f` and families `ψ` with square summable formal image. -/
theorem Blocks.inner_op (f : S.op.domain) (ψ : lp G 2) (hψ : Memℓp (S.formal ψ) 2) :
    inner ℂ (S.op f) ψ = inner ℂ (f : lp G 2) (⟨S.formal ψ, hψ⟩ : lp G 2) := by
  obtain ⟨s, hs⟩ := exists_support f
  rw [inner_eq_sum (S.op f) ψ (S.reach s) fun m hm => S.formal_zero_of_notMem s _ hs hm,
    inner_eq_sum (f : lp G 2) _ s hs]
  exact S.formal_symm s (S.reach s) (Finset.Subset.refl _) _ _ hs

theorem Blocks.symmetric : S.op.IsFormalAdjoint S.op := fun f g =>
  S.inner_op f (g : lp G 2) (S.memℓp_formal g)

variable [∀ i, CompleteSpace (G i)]

theorem dense_finSums : Dense (finSums ι G : Set (lp G 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have h : ∀ n, f n = 0 := fun n => by
    have hm : (lp.single 2 n (f n) : lp G 2) ∈ finSums ι G := ⟨{n}, fun i hi => by
      rw [Finset.mem_singleton] at hi
      exact lp.single_apply_ne 2 n (f n) hi⟩
    have h1 : inner ℂ (lp.single 2 n (f n) : lp G 2) f = 0 :=
      (Submodule.mem_orthogonal _ _).1 hf _ hm
    rw [lp.inner_single_left] at h1
    exact inner_self_eq_zero.1 h1
  exact lp.ext (funext h)

theorem Blocks.dense_domain : Dense (S.op.domain : Set (lp G 2)) := dense_finSums

/-- A square summable family with a square summable formal image is in the domain of the adjoint. -/
theorem Blocks.mem_adjoint (ψ : lp G 2) (hψ : Memℓp (S.formal ψ) 2) :
    ∃ h : ψ ∈ S.op.adjoint.domain, S.op.adjoint ⟨ψ, h⟩ = (⟨S.formal ψ, hψ⟩ : lp G 2) := by
  have hw : ∀ x : S.op.domain, inner ℂ (⟨S.formal ψ, hψ⟩ : lp G 2) (x : lp G 2)
      = inner ℂ ψ (S.op x) := fun x => by
    rw [← inner_conj_symm ψ (S.op x), S.inner_op x ψ hψ, inner_conj_symm]
  have hd : ψ ∈ S.op.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists ψ ⟨_, hw⟩
  exact ⟨hd, LinearPMap.adjoint_apply_eq S.dense_domain ⟨ψ, hd⟩ hw⟩

/-- The square summable families with square summable formal image, as elements of the domain of the adjoint. -/
def Blocks.toAdj (ψ : lp G 2) (hψ : Memℓp (S.formal ψ) 2) : S.op.adjoint.domain :=
  ⟨ψ, (S.mem_adjoint ψ hψ).choose⟩

theorem Blocks.adjoint_toAdj (ψ : lp G 2) (hψ : Memℓp (S.formal ψ) 2) :
    S.op.adjoint (S.toAdj ψ hψ) = (⟨S.formal ψ, hψ⟩ : lp G 2) :=
  (S.mem_adjoint ψ hψ).choose_spec

/-! ### The flux through a cut-off -/

omit [∀ i, CompleteSpace (G i)] in
/-- The commutator of the blocks with a cut-off `χ` that vanishes outside `s`, between two families. Outside
`s` and the indices reached from `s` all terms are zero. -/
noncomputable def Blocks.flux (χ : ι → ℝ) (s : Finset ι) (ψ ψ' : ∀ i, G i) : ℂ :=
  ∑ m ∈ s ∪ S.reach s, inner ℂ (ψ m)
    (∑ n ∈ S.nbr m, ((χ m - χ n : ℝ) : ℂ) • S.A m n (ψ' n))

omit [∀ i, CompleteSpace (G i)] in
theorem Blocks.flux_eq (χ : ι → ℝ) (s : Finset ι) (hχ : ∀ i, i ∉ s → χ i = 0) (ψ ψ' : ∀ i, G i) :
    S.flux χ s ψ ψ' = ∑ m ∈ s, (χ m : ℂ) * inner ℂ (ψ m) (S.formal ψ' m)
      - ∑ m ∈ s, (χ m : ℂ) * inner ℂ (S.formal ψ m) (ψ' m) := by
  -- the family cut off by `χ`
  let g : ∀ i, G i := fun i => (χ i : ℂ) • ψ' i
  have hg : ∀ i, i ∉ s → g i = 0 := fun i hi => by
    show (χ i : ℂ) • ψ' i = 0
    rw [hχ i hi, Complex.ofReal_zero, zero_smul]
  have h1 : ∀ m, inner ℂ (ψ m) (∑ n ∈ S.nbr m, ((χ m - χ n : ℝ) : ℂ) • S.A m n (ψ' n))
      = (χ m : ℂ) * inner ℂ (ψ m) (S.formal ψ' m) - inner ℂ (ψ m) (S.formal g m) := by
    intro m
    have h2 : ∑ n ∈ S.nbr m, ((χ m - χ n : ℝ) : ℂ) • S.A m n (ψ' n)
        = (χ m : ℂ) • S.formal ψ' m - S.formal g m := by
      rw [Blocks.formal, Blocks.formal, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      show _ = (χ m : ℂ) • S.A m n (ψ' n) - S.A m n ((χ n : ℂ) • ψ' n)
      rw [map_smul, Complex.ofReal_sub, sub_smul]
    rw [h2, inner_sub_right, inner_smul_right]
  have h3 : ∑ m ∈ s ∪ S.reach s, (χ m : ℂ) * inner ℂ (ψ m) (S.formal ψ' m)
      = ∑ m ∈ s, (χ m : ℂ) * inner ℂ (ψ m) (S.formal ψ' m) :=
    (Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [hχ m hm, Complex.ofReal_zero, zero_mul]).symm
  have h4 : ∑ m ∈ s ∪ S.reach s, inner ℂ (ψ m) (S.formal g m)
      = ∑ m ∈ s, (χ m : ℂ) * inner ℂ (S.formal ψ m) (ψ' m) := by
    have h5 := congrArg (starRingEnd ℂ)
      (S.formal_symm s (s ∪ S.reach s) Finset.subset_union_right g ψ hg)
    rw [map_sum, map_sum] at h5
    simp only [inner_conj_symm] at h5
    rw [h5]
    refine Finset.sum_congr rfl fun m _ => ?_
    show inner ℂ (S.formal ψ m) ((χ m : ℂ) • ψ' m) = _
    rw [inner_smul_right]
  rw [Blocks.flux, Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_sub_distrib, h3, h4]

omit [∀ i, CompleteSpace (G i)] in
/-- Cut-off inner products converge. -/
theorem tendsto_cutoff (u v : lp G 2) (χ : ℕ → ι → ℝ) (s : ℕ → Finset ι)
    (hs : ∀ R i, i ∉ s R → χ R i = 0) (hb : ∀ R i, |χ R i| ≤ 1)
    (hl : ∀ i, Tendsto (fun R => χ R i) atTop (𝓝 1)) :
    Tendsto (fun R => ∑ i ∈ s R, (χ R i : ℂ) * inner ℂ (u i) (v i)) atTop (𝓝 (inner ℂ u v)) := by
  have h1 : (fun R => ∑ i ∈ s R, (χ R i : ℂ) * inner ℂ (u i) (v i))
      = fun R => ∑' i, (χ R i : ℂ) * inner ℂ (u i) (v i) := by
    funext R
    refine (tsum_eq_sum fun i hi => ?_).symm
    rw [hs R i hi, Complex.ofReal_zero, zero_mul]
  rw [h1, lp.inner_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖(inner ℂ (u i) (v i) : ℂ)‖)
    (lp.summable_inner (𝕜 := ℂ) u v).norm (fun i => ?_) (Eventually.of_forall fun R i => ?_)
  · have h2 : Tendsto (fun R => (χ R i : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp (hl i)
    have h3 := h2.mul_const (inner ℂ (u i) (v i) : ℂ)
    rwa [Complex.ofReal_one, one_mul] at h3
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb R i)

/-- Finite cut-offs that converge to one. -/
structure CutOff (χ : ℕ → ι → ℝ) (s : ℕ → Finset ι) : Prop where
  support : ∀ R i, i ∉ s R → χ R i = 0
  bound : ∀ R i, |χ R i| ≤ 1
  tendsto_one : ∀ i, Tendsto (fun R => χ R i) atTop (𝓝 1)

/-- The boundary form is the limit of the flux through the cut-offs. -/
theorem Blocks.tendsto_flux {χ : ℕ → ι → ℝ} {s : ℕ → Finset ι} (hχ : CutOff χ s) (ψ ψ' : lp G 2)
    (hψ : Memℓp (S.formal ψ) 2) (hψ' : Memℓp (S.formal ψ') 2) :
    Tendsto (fun R => S.flux (χ R) (s R) ψ ψ') atTop
      (𝓝 (boundaryForm S.op (S.toAdj ψ hψ) (S.toAdj ψ' hψ'))) := by
  have h1 := (tendsto_cutoff ψ (⟨S.formal ψ', hψ'⟩ : lp G 2) χ s hχ.support hχ.bound hχ.tendsto_one).sub
    (tendsto_cutoff (⟨S.formal ψ, hψ⟩ : lp G 2) ψ' χ s hχ.support hχ.bound hχ.tendsto_one)
  have h2 : boundaryForm S.op (S.toAdj ψ hψ) (S.toAdj ψ' hψ')
      = inner ℂ ψ (⟨S.formal ψ', hψ'⟩ : lp G 2) - inner ℂ (⟨S.formal ψ, hψ⟩ : lp G 2) ψ' := by
    rw [boundaryForm, S.adjoint_toAdj, S.adjoint_toAdj]
    rfl
  rw [h2]
  exact h1.congr fun R => (S.flux_eq (χ R) (s R) (hχ.support R) ψ ψ').symm

/-- **Flux criterion on a Hilbert sum.** Two square summable families with square summable formal images and a
non-zero limit of the flux: the operator on the finite sums is closable, its closure is not self-adjoint. -/
theorem Blocks.flux_criterion {χ : ℕ → ι → ℝ} {s : ℕ → Finset ι} (hχ : CutOff χ s) (ψ ψ' : lp G 2)
    (hψ : Memℓp (S.formal ψ) 2) (hψ' : Memℓp (S.formal ψ') 2) (L : ℂ) (hL : L ≠ 0)
    (hlim : Tendsto (fun R => S.flux (χ R) (s R) ψ ψ') atTop (𝓝 L)) :
    S.op.IsClosable ∧ ¬ IsSelfAdjoint S.op.closure := by
  refine ⟨isClosable S.dense_domain S.symmetric,
    closure_not_selfAdjoint S.dense_domain S.symmetric (S.toAdj ψ hψ) (S.toAdj ψ' hψ') ?_⟩
  rwa [tendsto_nhds_unique (S.tendsto_flux hχ ψ ψ' hψ hψ') hlim]

/-- **Infinitely many independent streams of one sign.** If the limits of the flux of an infinite set of such
families are diagonal, `c i * i` with all `c i` of the sign of `e`, then `T* φ = e i φ` has infinitely many
independent solutions. -/
theorem Blocks.flux_infinite {χ : ℕ → ι → ℝ} {s : ℕ → Finset ι} (hχ : CutOff χ s) (e : ℝ)
    {κ : Type*} [Infinite κ] (ψ : κ → lp G 2) (hψ : ∀ a, Memℓp (S.formal (ψ a)) 2)
    (c : κ → ℝ) (hc : ∀ a, 0 < e * c a)
    (hdiag : ∀ a, Tendsto (fun R => S.flux (χ R) (s R) (ψ a) (ψ a)) atTop
      (𝓝 ((c a : ℂ) * Complex.I)))
    (hoff : ∀ a b, a ≠ b → Tendsto (fun R => S.flux (χ R) (s R) (ψ a) (ψ b)) atTop (𝓝 0)) :
    LinearIndependent ℂ ψ ∧ ¬ FiniteDimensional ℂ (defect S.op ((e : ℂ) * Complex.I)) := by
  have h := defect_infinite_of_diagonal S.dense_domain S.symmetric e
    (fun a => S.toAdj (ψ a) (hψ a)) c hc
    (fun a => tendsto_nhds_unique (S.tendsto_flux hχ _ _ _ _) (hdiag a))
    (fun a b hab => tendsto_nhds_unique (S.tendsto_flux hχ _ _ _ _) (hoff a b hab))
  refine ⟨?_, h.2⟩
  exact h.1.map' S.op.adjoint.domain.subtype (Submodule.ker_subtype _)

end

end TU
