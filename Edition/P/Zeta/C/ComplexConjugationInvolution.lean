/- Reading edition
Shows every number field admits a complex embedding together with a Galois element of
order dividing two acting as complex conjugation on it.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem exists_conj_involution : ∃ (φ : M →+* ℂ) (τ : Gal(M/ℚ)), ComplexEmbedding.IsConj φ τ ∧ τ * τ = 1 := by
  obtain ⟨φ⟩ : Nonempty (M →+* ℂ) := inferInstance
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  have h : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨φ, σ.symm, h, ?_⟩
  ext x
  simpa [AlgEquiv.mul_apply] using ComplexEmbedding.isConj_apply_apply h x

end ZetaTheory.AuxiliaryInterpolation
