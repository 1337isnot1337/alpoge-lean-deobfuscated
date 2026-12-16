/- Reading edition
Defines the convolution defect at an integer step and formulates its summability, prime
sum estimates, and bounds for reduction errors in distance and Gram values.
-/

import P.NumberFields.G.GeneratedSubmoduleDefectConditionsPart3
import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def convolutionStepDefect (A : LocalExpansionData) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.placeImage ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def MapVectorStepSumFormula : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    A.B.mapVector ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (convolutionStepDefect A ℓ y z R i).toReal

def StepDefectLogSummability : Prop :=
  ∀ (A : LocalExpansionData) (y z : A.M.F) (R : ℕ) (i : ℤ), A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    (∀ ℓ, convolutionStepDefect A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (convolutionStepDefect A ℓ y z R i).toReal

def MapVectorSumBound : Prop :=
  ∀ (A : LocalExpansionData) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    logWeightedSumBound (fun ℓ => A.B.mapVector ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def ReductionConvolutionStepBound : Prop :=
  ∀ (A : LocalExpansionData) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)) (i : ℤ), A.isFiniteBasic y →
    A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    ∑ τ ∈ s, ValuedLattice.rel ((A.reduceFiltration ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.reduceFiltration ⟨P, τ⟩ y ⊞₂ A.reduceFiltration ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (convolutionStepDefect A P y z R i).toReal

def ReductionConvolutionL1Bound : Prop :=
  ∀ (A : LocalExpansionData) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)), A.isFiniteBasic y → A.isFiniteBasic z →
    LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂Filtration2.jointMeasure (A.reduceFiltration ⟨P, τ⟩ (y ⊞₂ z)) (A.reduceFiltration ⟨P, τ⟩ y ⊞₂ A.reduceFiltration ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.mapVector P y z)

def ReductionDistanceGramBounds : Prop :=
  ∀ (A : LocalExpansionData) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    A.ImportedBelow (fun P => dist (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ^ 2) (fun ℓ => 8 * R * A.B.mapVector ℓ y z) ∧
    A.ImportedBelow (fun P => pairing2 (A.reduceFiltration P y) (A.reduceFiltration P z) - pairing2 y z) (fun ℓ => 4 * R * A.B.mapVector ℓ y z)

end ArithmeticCore.NumberFields.BoxEstimates.Box
