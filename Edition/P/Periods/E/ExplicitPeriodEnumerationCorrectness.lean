/- Reading edition
Defines a finite period encoding enumeration and states its soundness and completeness for
abelian varieties satisfying the specified reduction condition under weighted tangent
height bounds.
-/

import P.Periods.P.PartialPeriodEncodingEnumeration
import P.Periods.E.ExplicitPresentationSizeBounds

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois Witnesses

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def encodingsOfHeightBound (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (RawEncoding n) :=
  let S := searchBound (b + n) (arithmeticModulusBound T δ b) E
  let k := (dimensionAdjustedFactorialBound (b + n) S).factorial
  let H := presentationCoefficientBound (b + n) (arithmeticModulusBound T δ b) S + 2 * certificateDenominator b k ^ 2
  boundedEncodings T δ b k H (fieldSearchBound T H)

def periodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (RawEncoding n) :=
  encodingsOfHeightBound T (uniformLevelHeightBound e C (b + n)) δ b

def PeriodEnumerationCorrect : Prop := ∀ e C, HeightFunctions.EliminationBound e C → ∀ (K : ComplexSubfield) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basisCombination2 β δ) →
      (∀ x ∈ periodEncodings T e C δ b, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A) ∧
        ∀ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A → ∃ x ∈ periodEncodings T e C δ b, QuotientRepresentation (x.realize2 β) A

end PeriodLatticeRealization.PeriodEncodingEnumeration
