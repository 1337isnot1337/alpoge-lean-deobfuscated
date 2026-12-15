/- Reading edition
Defines a partial enumeration by searching for a bounded splitting presentation and
decodes rational coordinate lists using a number field basis.
-/

import P.ExplicitBounds.A.AlgebraicHomomorphismsOfGeometricPoints
import P.Periods.P.ProjectiveEquationEncodingOfVarieties
import P.Periods.E.ExplicitPeriodEncodingSearch

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Finset Matrix AckermannUniformBounds

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def basis_form_evaluation_consequence (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsForm2 n)) :=
  (Nat.rfind fun B => Part.some (decide (existsBoundedSplitPresentation T H B fun _ => True))).map (uniform_bounds_of_system_bounds T δ b k H)

def partialEncodingsOfHeightBound (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm2 n)) :=
  let S := heightSupportEncodingBound (b + n) (arithmeticModulusBound T δ b) E
  let k := (dimensionAdjustedFactorialBound (b + n) S).factorial
  basis_form_evaluation_consequence T δ b k (presentationCoefficientBound (b + n) (arithmeticModulusBound T δ b) S + 2 * certificateDenominator b k ^ 2)

def partialPeriodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm2 n)) :=
  partialEncodingsOfHeightBound T (uniformLevelHeightBound e C (b + n)) δ b

noncomputable def encodingCode {K : AlgebraicIntermediateField2} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : AlgebraicClosureRat :=
  (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsForm2.joinAt {K : AlgebraicIntermediateField2} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsForm2 n) :
    VarietyEncoding :=
  (x.1.map (encodingCode β), x.2.map (·.map (Prod.map (encodingCode β) id)))

end PeriodLatticeRealization.PeriodEncodingEnumeration
