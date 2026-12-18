/- Reading edition
Bounds the cardinality of a model field by the continuum and embeds characteristic zero
fields of that size into ℂ, yielding complex embeddings for intermediate fields.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace intermediate_field_complex_embedding

theorem mk_le_continuum_of_model (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K]
    (Y : ArithmeticCore.V.SchemeSetting2.ImportedModel L K) : Cardinal.mk K ≤ Cardinal.continuum := by
  have h := IntermediateField.cardinalMk_adjoin_le L (Set.range Y.x)
  rw [Y.coordinatesGenerateField] at h
  have hK : Cardinal.mk K = Cardinal.mk (⊤ : IntermediateField L K) :=
    Cardinal.mk_congr IntermediateField.topEquiv.toEquiv.symm
  have hL : Cardinal.mk L ≤ Cardinal.continuum := by
    rw [← Cardinal.mk_complex]
    exact Cardinal.mk_le_of_injective (algebraMap L ℂ).injective
  have hx : Cardinal.mk (Set.range Y.x) ≤ Cardinal.continuum :=
    (Set.countable_range Y.x).le_aleph0.trans Cardinal.aleph0_le_continuum
  rw [hK]
  exact h.trans (max_le (max_le hL hx) Cardinal.aleph0_le_continuum)

theorem nonempty_hom_complex_of_mk_le_continuum (E : Type) [Field E] [CharZero E]
    (hE : Cardinal.mk E ≤ Cardinal.continuum) : Nonempty (E →+* ℂ) := by
  let P := MvPolynomial ℂ E
  let F := FractionRing P
  let Ω := AlgebraicClosure F
  let i : E →+* Ω := (algebraMap F Ω).comp ((algebraMap P F).comp (algebraMap E P))
  have hi : Function.Injective i := i.injective
  have : CharZero Ω := charZero_of_injective_ringHom hi
  have hP : Cardinal.mk P = Cardinal.continuum := by
    rw [MvPolynomial.cardinalMk_eq_max, Cardinal.mk_complex]
    exact le_antisymm (max_le (max_le hE le_rfl) Cardinal.aleph0_le_continuum)
      ((le_max_right _ _).trans (le_max_left _ _))
  have hCardEq : Cardinal.mk Ω = Cardinal.continuum := by
    apply le_antisymm
    · have h := Algebra.IsAlgebraic.cardinalMk_le_max F Ω
      rw [Cardinal.mk_fractionRing, hP] at h
      exact h.trans (max_le le_rfl Cardinal.aleph0_le_continuum)
    · rw [← hP]
      exact Cardinal.mk_le_of_injective
        ((algebraMap F Ω).injective.comp (IsFractionRing.injective P F))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := Ω) (L := ℂ)
    (by rw [hCardEq]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (hCardEq.trans Cardinal.mk_complex.symm))
  exact ⟨e.toRingHom.comp i⟩

end intermediate_field_complex_embedding

theorem intermediate_field_complex_embedding : IntermediateFieldComplexEmbedding := by
  intro L K _ _ _ _ E hY
  obtain ⟨Y⟩ := hY
  have : CharZero L := (algebraMap L ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : CharZero E := (E.val : E →ₐ[L] K).toRingHom.charZero
  exact intermediate_field_complex_embedding.nonempty_hom_complex_of_mk_le_continuum E
    ((Cardinal.mk_le_of_injective Subtype.val_injective).trans (intermediate_field_complex_embedding.mk_le_continuum_of_model L K Y))

end ArithmeticCore.imports
