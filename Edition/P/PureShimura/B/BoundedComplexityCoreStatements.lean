/- Reading edition
Restates the uniform generator, Cartan double coset refinement and polynomial deformation
hypotheses with explicit complexity bounds on the constants, packaged through
bounded-exponent and level-control combinators.
-/

import P.PureShimura.F.FrobeniusAndCartanCoreStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.S.SegmentOutputPredicatesForPrimeReduction
import P.PureShimura.B.BoundedConstantGroupStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicFrobeniusLift
open Matrix Complex Datum2 NumberField
open Transfer4 (RulePiece boundedIntegralGeneratorData coordWeight WeightedLieData)
open SourceHypotheses (Good shareChannel Condition weightedSimplex)
def UniformGeneratorsBounded (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition r₀))) (PureShimuraBounds2.Y.affineLineGrading 37) PureShimuraBounds2.Y.Condition fun (c : ℕ) => PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition r₀))) (PureShimuraBounds2.Y.affineLineGrading 37) PureShimuraBounds2.Y.Condition fun (c' : ℕ) => PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition r₀))) (PureShimuraBounds2.Y.affineLineGrading 37) PureShimuraBounds2.Y.Condition fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : RulePiece p) y γ, tailComplementSum v → Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Good (S.C D) v y →
    (S.C D).GaloisCompatibleData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ PureShimuraBounds2.QuantitativeReduction.hasBoundedIntegralGenerator p (p ^ c') δ
variable {n l : ℕ} (H : WeightedLieData n l) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def CartanRefinementBounded : Prop := FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, FiniteGrowthAlgebra.IsDVRWithUniformizer O ϖ → FiniteGrowthAlgebra.withinBounds c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → InDoubleCoset H Λ O.toSubring ϖ μ b →
    InDoubleCoset H Λ O.toSubring ϖ μ (H.scale2 (-ν) ϖ * b * H.scale2 ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ FiniteGrowthAlgebra.G H Λ O.toSubring, ∀ u, w * H.scale2 μ u = H.scale2 μ' u * w) ∧ isPrimrecApproximation H Λ O.toSubring ϖ ν k₀ ∧
      isPrimrecApproximation H Λ O.toSubring ϖ (ν + μ') k ∧ isPrimrecApproximation H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.scale2 μ' ϖ * k'
def PolynomialDeformationBounded : Prop := FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  FiniteGrowthAlgebra.withinBounds c O.toSubring → ∀ ν k, isPrimrecApproximation H Λ O.toSubring ϖ ν k → ∃ B : SquareMatrix _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ FiniteGrowthAlgebra.T H O.toSubring ∧
    isPrimrecApproximation H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end PureShimura2.PadicFrobeniusLift
