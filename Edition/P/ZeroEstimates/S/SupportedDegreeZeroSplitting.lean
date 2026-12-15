/- Reading edition
Defines the set of degree-zero vectors determined by a variable, shows it is a tangent
realization, and splits squared distances and box sums of such vectors across mutually
independent coordinates.
-/

module
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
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
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (A : ArithmeticModel)

def stabilizerSlice {Γ : Type} (Z : SampleDomain → Γ) : Set A.M.F := {x | Invariant2 Z x ∧ x.mean2 = 0}

theorem tangent_realization_stabilizer_slice {Γ : Type} (Z : SampleDomain → Γ) : IsBoxCone (stabilizerSlice A Z) := by
  refine ⟨⟨ImportedChain.fixedByStabilizer_zero Z, Filtration2.first_moment_eq_zero2⟩, fun c x hx => ⟨TowerApproximation.fixed_smul hx.1 c, ?_⟩,
    fun x hx y hy => ⟨TowerApproximation.fixed_box hx.1 hy.1, ?_⟩⟩
  · rw [Filtration2.degree_smul, hx.2, mul_zero]
  · rw [Filtration2.degree_box, hx.2, hy.2, add_zero]

theorem dist_sq_and_box_sum_of_mutually_indep {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep inputFamily)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ stabilizerSlice A (inputFamily k)) (hx' : ∀ k, x' k ∈ stabilizerSlice A (inputFamily k)) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := indep_sum_with_extra_factor (W := A.toEquivariantModel) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => tangent_realization_stabilizer_slice A (inputFamily k))
    (fun k y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ImportedChain.fixedByStabilizer_zero _) (ImportedChain.fixedByStabilizer_zero _)
  refine ⟨?_, hb⟩
  simpa using hd

end ZeroEstimates
