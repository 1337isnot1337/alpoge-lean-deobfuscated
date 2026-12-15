/- Reading edition
Defines the stabilizer fixed elements with vanishing first moment, shows they form a
tangent realization, and proves box sums of independent families satisfy a Pythagorean
distance identity.
-/

module
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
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
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (A : ArithmeticModel)

def centeredFixedSet {Γ : Type} (Z : SampleDomain → Γ) : Set A.M.F := {x | Invariant2 Z x ∧ x.mean2 = 0}

theorem tangentRealization_centeredFixed {Γ : Type} (Z : SampleDomain → Γ) : IsBoxCone (centeredFixedSet A Z) := by
  refine ⟨⟨ImportedChain.fixed_by_stabilizer_zero Z, Filtration2.first_moment_eq_zero2⟩, fun c x hx => ⟨TowerApproximation.fixed_smul hx.1 c, ?_⟩,
    fun x hx y hy => ⟨TowerApproximation.fixed_box hx.1 hy.1, ?_⟩⟩
  · rw [Filtration2.degree_smul, hx.2, mul_zero]
  · rw [Filtration2.degree_box, hx.2, hy.2, add_zero]

theorem dist_boxSum_of_indep {κ : Type} [Fintype κ] {Γ : κ → Type} {projection4 : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep projection4)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ centeredFixedSet A (projection4 k)) (hx' : ∀ k, x' k ∈ centeredFixedSet A (projection4 k)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := indep_sum_with_extra_factor (W := A.toEquivariantModel) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => tangentRealization_centeredFixed A (projection4 k))
    (fun k y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ImportedChain.fixed_by_stabilizer_zero _) (ImportedChain.fixed_by_stabilizer_zero _)
  refine ⟨?_, hb⟩
  simpa using hd

end ZeroEstimates
