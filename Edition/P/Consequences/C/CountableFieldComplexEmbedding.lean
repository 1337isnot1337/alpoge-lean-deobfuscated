/- Reading edition
Constructs an embedding of every countable characteristic zero field into ℂ using an
algebraically closed rational function field extension of continuum cardinality.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace ArithmeticResults

open Cardinal

private abbrev complexIndexedFunctionField (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev functionFieldAlgebraicClosure (K : Type) [Field K] : Type :=
  AlgebraicClosure (complexIndexedFunctionField K)

private theorem card_function_field_closure_eq_complex (K : Type) [Field K] [Countable K] :
    #(functionFieldAlgebraicClosure K) = #ℂ := by
  apply le_antisymm
  · calc #(functionFieldAlgebraicClosure K)
        ≤ max #(complexIndexedFunctionField K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → functionFieldAlgebraicClosure K := fun z ↦
      algebraMap (complexIndexedFunctionField K) (functionFieldAlgebraicClosure K)
        (algebraMap (MvPolynomial ℂ K) (complexIndexedFunctionField K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (complexIndexedFunctionField K) (functionFieldAlgebraicClosure K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (complexIndexedFunctionField K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem countable_char_zero_embeds_complex : CountableCharZeroEmbedsInComplex := by
  intro K _ _ _
  have hM : ℵ₀ < #(functionFieldAlgebraicClosure K) := by
    rw [card_function_field_closure_eq_complex, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (card_function_field_closure_eq_complex K))
  exact ⟨e.toRingHom.comp (algebraMap K (functionFieldAlgebraicClosure K))⟩

end ArithmeticResults
