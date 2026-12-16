/- Reading edition
Proves that reducing filtrations at a prime commutes with the renaming group action,
preserves first moment and norm, is distance nonincreasing, preserves boundedness and grid
conditions, and matches reduced adapted embeddings.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability
import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.G.GeneratedFamilyFiniteLatticeClosure
import P.Auxiliary.G.GeneratedSubobjectsAndReduction
import P.Auxiliary.C.ConeInputAndLocalPlaceData
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Filtrations.V.ValuationPreservingLatticeMapTransfer
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.ReductionCompatibility3
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L) {y z : h.W.M.F}

theorem reduce_action (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) : h.restrictValue p (h.W.modularAction g y) = (h.A.res p.1.P).modularAction g (h.restrictValue p y) := by
  apply Filtration2.ext; funext a
  simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map, EquivariantModel.actOn_step]
  rw [h.approx9, h.approx9]
  exact h.map_renaming_eq_action p.1.P p.2 p.1.ι g _

theorem degree_reduce (y : h.W.M.F) : (h.restrictValue p y).mean2 = y.mean2 ∧ norm2 (h.restrictValue p y) = norm2 y := by
  exact ⟨Filtration2.degree_map2 (h.res p).red (fun S => (h.res p).dim_red S) (h.res p).red_top y,
    (Filtration2.FiltrationGeometry.inner_le_map_and_norm_map (h.res p).red (fun S => (h.res p).dim_red S) (h.res p).red_top y y).2⟩

theorem lipschitz_reduce (y z : h.W.M.F) : dist (h.restrictValue p y) (h.restrictValue p z) ≤ dist y z := by
  unfold LocalExpansionData.restrictValue ReductionData6.restrictValue
  simpa using (Filtration2.lipschitz_map (h.res p).red (fun S => (h.res p).dim_red S) (h.res p).red_top).dist_le_mul y z

theorem reduce_range_and_grid {δ R : ℝ} :
    (IsBoundedBy y R → IsBoundedBy (h.restrictValue p y) R) ∧ (IsDiscreteBounded y δ R → IsDiscreteBounded (h.restrictValue p y) δ R) := by
  exact PrimeCoordinates.map_preserves_bounds_and_grid (h.res p).red (fun S => (h.res p).dim_red S) (h.res p).red_top

theorem reduce_filtration_of_adapted (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) : h.restrictValue p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply Filtration2.ext; funext a
  simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]
  rw [h.filtrationStep x a hx, h.approx9, h.primeEmbedSpec p.1.P p.2 p.1.ι, ← h.A.reduce_filtration_of_adapted p.1.P hx, ArithmeticModel.step_reduce]

end ZeroEstimates.Field.ReductionCompatibility3
