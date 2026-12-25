import TUBlock
/-! An exchange symmetry that reverses the sign of the operator makes the two deficiency spaces equally large. -/
namespace TU

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `U` is unitary; every `x` in the domain of `T` is `U y` with `y` in the domain and `T x = -U (T y)`. Then `U` maps
the solutions of `T* φ = z φ` to solutions of `T* φ = -z φ`. -/
theorem exchange_mem {T : E →ₗ.[ℂ] E} (U : E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x : T.domain, ∃ y : T.domain, U (y : E) = x ∧ T x = -U (T y)) {z : ℂ} {φ : E}
    (h : φ ∈ defect T z) : U φ ∈ defect T (-z) := by
  rw [mem_defect] at h ⊢
  intro x
  obtain ⟨y, h1, h2⟩ := hU x
  have h3 : inner ℂ (U (T y)) (U φ) = inner ℂ (T y) φ := U.inner_map_map (T y) φ
  have h4 : inner ℂ (U (y : E)) (U φ) = inner ℂ (y : E) φ := U.inner_map_map (y : E) φ
  rw [h2, ← h1, inner_neg_left, h3, h4, h y]
  ring

theorem exchange_infinite {T : E →ₗ.[ℂ] E} (U : E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x : T.domain, ∃ y : T.domain, U (y : E) = x ∧ T x = -U (T y)) {z : ℂ}
    (h : ¬ FiniteDimensional ℂ (defect T z)) : ¬ FiniteDimensional ℂ (defect T (-z)) := by
  intro hfin
  let f : defect T z →ₗ[ℂ] defect T (-z) :=
    { toFun := fun φ => ⟨U (φ : E), exchange_mem U hU φ.2⟩
      map_add' := fun a b => Subtype.ext (map_add U (a : E) (b : E))
      map_smul' := fun k a => Subtype.ext (map_smul U k (a : E)) }
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (U.injective (congrArg (fun q : defect T (-z) => (q : E)) hab))
  exact h (FiniteDimensional.of_injective f hf)

end TU
