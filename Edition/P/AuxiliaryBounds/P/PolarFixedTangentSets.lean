/- Reading edition
Defines stabilizer fixed elements lying in the fixed polar, shows they form a tangent
realization, and proves box sums of independent families satisfy an additive squared
distance identity.
-/

module
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.AuxiliaryBounds.I.ImportedChainScaleConstants
import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def stabilizerSlice2 {Γ : Type} (Z : SampleDomain → Γ) : Set h.W.M.F := {x | Invariant2 Z x ∧ InFixedPolar x}

theorem tangent_realization_stabilizer_slice2 {Γ : Type} (Z : SampleDomain → Γ) : IsBoxCone (stabilizerSlice2 h Z) := by
  refine ⟨⟨ImportedChain.fixed_by_stabilizer_zero Z, DigitPartitionGeometry.zero_inFixedPolar⟩, fun c x hx => ⟨TowerApproximation.fixed_smul hx.1 c,
    h.polar_weighted_box.2.2 c x hx.2⟩, fun x hx y hy => ⟨TowerApproximation.fixed_box hx.1 hy.1, h.polar_weighted_box.2.1 x y hx.2 hy.2⟩⟩

theorem dist_sq_and_box_sum_of_mutually_indep2 {κ : Type} [Fintype κ] {Γ : κ → Type} {vars2 : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep vars2)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ stabilizerSlice2 h (vars2 k)) (hx' : ∀ k, x' k ∈ stabilizerSlice2 h (vars2 k)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.isDense
  obtain ⟨-, hd, -, hb⟩ := indep_sum_with_extra_factor (W := h.W) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => tangent_realization_stabilizer_slice2 h (vars2 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ImportedChain.fixed_by_stabilizer_zero _) (ImportedChain.fixed_by_stabilizer_zero _)
  refine ⟨?_, hb⟩
  simpa using hd

end ZeroEstimates.Field.Quantitative2
