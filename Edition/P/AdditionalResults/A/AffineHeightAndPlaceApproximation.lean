/- Reading edition
Defines an affine real-valued invariant on Q̄ from projective coordinates and a
proposition relating an index-one condition on Q̄-algebra maps with arbitrary-order
approximation and a negative-order pole constraint.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.D.DynamicalHeightsAndOrbitDependence
import P.AdditionalResults.C.CommensurableDegreeOrbitSemilinear
import P.AdditionalResults.P.PlaceRestrictionAndProductFormula
import P.AdditionalResults.T.ThreeModuleDependencyBundle
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
import P.AdditionalResults.C.ConeDerivationsAndValuationBounds
import P.AdditionalResults.P.PolynomialTaylorBoundsAndJacobianCovers
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
import P.AdditionalResults.C.CoordinatewisePolynomialOrbitReturns
set_option autoImplicit false
open Polynomial Filter IntermediateField ArithmeticBackground
open scoped ENNReal
noncomputable section
namespace SupportingFramework

def affineHeight3 (a : AlgNumbers) : ℝ := BoundContext.algebraicTupleLogHeight ![1, a]

def CurveValuationNormalization : Prop := ∀ (E L : Type) [Field E] [Algebra AlgNumbers E] [OneVariableFunctionField AlgNumbers E] [Field L] [Algebra AlgNumbers L] [OneVariableFunctionField AlgNumbers L]
  (φ : E →ₐ[AlgNumbers] L) (w : IndexSet AlgNumbers L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin AlgNumbers s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.OrderGE (a - φ b) n) → ramificationBound φ w = 1) ∧
  (ramificationBound φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.OrderGE (a - φ b) n) ∧
  ∀ (F : AlgNumbers[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin AlgNumbers {x, x'} = ⊤ → w.ord2 x < 0 → w.ord2 x = -1

end SupportingFramework
