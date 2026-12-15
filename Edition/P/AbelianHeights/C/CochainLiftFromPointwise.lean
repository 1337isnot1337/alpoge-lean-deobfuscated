/- Reading edition
Derives the cochain-level homogeneous lifting statement by applying the pointwise
supported homogeneous lift to each subset component of a bounded cochain.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex

private lemma nonnegExponentsOutside_zero {ι B : Type*} [CommRing B] (J : Finset ι) :
    NonnegExponentsOutside J (0 : LaurentRing ι B) := by
  simp [NonnegExponentsOutside]

private lemma laurentHomogeneous_zero {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    hasTotalDegree m (0 : LaurentRing ι B) := by
  simp [hasTotalDegree]

theorem cochainLift_of_pointwise : CochainLiftFromPointwise.{u} := by
  intro hPremise ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => hPremise ι B C j J m (e J) (he.hLift38 J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J hJCard => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact hJCard (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact nonnegExponentsOutside_zero J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact laurentHomogeneous_zero _
  · by_cases h : J.card = n
    · simp only [resolutionDiff, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [resolutionDiff, h, he0]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
