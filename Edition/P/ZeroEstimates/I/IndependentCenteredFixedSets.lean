/- Reading edition
Defines centered stabilizer-fixed sets, proves closure under nonnegative scaling and box
addition, and establishes squared distance additivity for mutually independent
coordinates.
-/

module
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.ZeroEstimates.L.LocalExpansionHeightDefinitions
import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def stabilizerSlice {Γ : Type} (Z : SampleDomain → Γ) : Set h.W.M.F := {x | Invariant2 Z x ∧ InFixedPolar x}

theorem tangent_realization_stabilizer_slice {Γ : Type} (Z : SampleDomain → Γ) : IsBoxCone (stabilizerSlice h Z) := by
  refine ⟨⟨ImportedChain.fixedByStabilizer_zero Z, DigitPartitionGeometry.zero_inFixedPolar⟩, fun c x hx => ⟨TowerApproximation.fixed_smul hx.1 c,
    h.polar_weighted_box.2.2 c x hx.2⟩, fun x hx y hy => ⟨TowerApproximation.fixed_box hx.1 hy.1, h.polar_weighted_box.2.1 x y hx.2 hy.2⟩⟩

theorem dist_sq_and_box_sum_of_mutually_indep {κ : Type} [Fintype κ] {Γ : κ → Type} {vars2 : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep vars2)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ stabilizerSlice h (vars2 k)) (hx' : ∀ k, x' k ∈ stabilizerSlice h (vars2 k)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.isDense
  obtain ⟨-, hd, -, hb⟩ := indep_sum_with_extra_factor (W := h.W) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => tangent_realization_stabilizer_slice h (vars2 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ImportedChain.fixedByStabilizer_zero _) (ImportedChain.fixedByStabilizer_zero _)
  refine ⟨?_, hb⟩
  simpa using hd

end ZeroEstimates.Field.Quantitative2
