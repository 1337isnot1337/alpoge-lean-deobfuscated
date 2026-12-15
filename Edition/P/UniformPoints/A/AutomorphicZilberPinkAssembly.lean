/- Reading edition
Combines transfer from ℂ, decomposition into irreducible pieces, ratio generation and the
uniform vanishing statement to assemble the bounded automorphic target from its component
implications.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.B.BoundedAutomorphicZilberPinkStatement
import P.AdditionalResults.U.UltrafilterSpecializationAndHeights

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set GT
open UniformBounds2 (ForAllDerivationBases ForAllAlgClosedCharZero)
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)
open SmoothHypersurfaces2.Vojta (HasComputableWitness)
def DegreeBound2 (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → Diophantine3.SpecializationStatements.Control C ((· ∘ π) '' Diophantine3.SpecializationStatements.basicLocallyClosedSet q w)
def CoeffTailComplementSum : Prop := HasComputableWitness (DegreeBound2 ℂ)
def boundedFormsVanishAllFields : Prop := HasComputableWitness fun σ C => ForAllAlgClosedCharZero fun k _ => DegreeBound2 k σ C
def complexFormsTransfer : Prop := CoeffTailComplementSum → boundedFormsVanishAllFields
def IrreducibleCoverFromFramework : Prop := boundedFormsVanishAllFields → HolomorphicCoordinateHeightComparison
def PeriodRepresentationAboveLevel : Prop := ∀ μ : ℕ → ℕ, Computable μ → Uniformly2 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Coordinates4.Irred2 X Z ∧ ∃ e ≤ B, σ ≤ e ∧ CutOutInWeight2 e Z ∧ ¬ Dominates2 (μ e) Z
def cutoutGivesPeriodRepresentation : Prop := HolomorphicCoordinateHeightComparison → Uniform3 → PeriodRepresentationAboveLevel
def largeWeightRatiosGenerate : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => UniformBounds2.FinitenessOverClosure k K → ∀ m > 0, UniformBounds2.HasNonzeroTaggedElement k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, UniformBounds2.RatiosGenerate k (UniformBounds2.inWidth D w : Set K)
def rightInvertibleDominates : Prop := HasComputableWitness fun σ C => ForAllAlgClosedCharZero fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), CutOutInWeight2 σ X → IsRightInvertible σ X → Dominates2 C X
def BoundsFromUniformity : Prop := rightInvertibleDominates → Uniform3 → PeriodRepresentationAboveLevel → UniformForSubfield ∧ UniformComponentCover
def boundedGivesOrderedLevels : Prop := UniformBounds2.GeneralPosition2.Bounded2 → UniformRecursiveStep
def RecursiveStepStatement : Prop := Uniform3 → BoundedHomogeneousRelation
theorem uniform_bounds_of_inputs (u : Uniform3) (cmp : HolomorphicCoordinateHeightComparison) (hUniformHeight3 : cutoutGivesPeriodRepresentation) (bne : rightInvertibleDominates) (uniform_bound_of_parameter_composition : BoundsFromUniformity) (uniform_regular_bound_of_ultrafilter : boundedGivesOrderedLevels) (b : UniformBounds2.GeneralPosition2.Bounded2) (recursive_step_statement_of_inputs : RecursiveStepStatement) : AllUniformBounds2 :=
  have l := uniform_bound_of_parameter_composition bne u (hUniformHeight3 cmp u)
  ⟨l.1, l.2, uniform_regular_bound_of_ultrafilter b, recursive_step_statement_of_inputs u⟩
end UniformPoints2
