/- Reading edition
Shows standard digit coordinates depend only on the initial coordinate set, model points
are supported there and lie in the fixed polar, and adapted corrections cancel between
distinct model points.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.O.OppositeModelPointsAtDistinctResidues
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.CoordinateModels.D.DigitSplitOutsideOutputs
public import P.CoordinateModels.L.LowBlockFiltrationEstimates
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace PointModelSupport

theorem digit_coords_depend_on_initial : DependsOn (digitIndex (p := p) ι r) ((initialCoordSet (p ^ (0 + 1)) ι (r + 1) : Finset CoordSlot) : Set CoordSlot) := by
  intro ω ω' h
  funext l
  exact basis_form_dependsOn_of_mem (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := initialCoordSet (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem point_model_supported (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    SupportedOn (initialCoordSet (p ^ (0 + 1)) ι (r + 1)) (point2 S U lam ι r v) := by
  have h1 : SupportedOn (initialCoordSet (p ^ (0 + 1)) ι (r + 1)) (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v) :=
    Invariant2.supported_on_of_depends_on (nodeShellPoint_fixedByStabilizer S (decreasing_profiles_descending_family hW hUo hUI) digit_coords_nondegenerate v) digit_coords_depend_on_initial
  have h2 := (S.tail_props (ι := ι) hWithin4 0 (r + 1)).2.2
  exact (supported_on_closed_subcone _).1.box _ h1 _ ((supported_on_closed_subcone _).1.smul _ _ h2)

theorem point_model_in_fixed_polar (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    InFixedPolar (point2 S U lam ι r v) := by
  obtain ⟨indexSet, hN, hL⟩ := S.tail_props (ι := ι) hWithin4 0 (r + 1)
  have hLowBlockSpec : SupportedOn (initialCoordSet (p ^ (0 + 1)) ι (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) :=
    LowBlockEstimates.block_element_supported_initial S hWithin4.pf le_rfl
  have hLowInFixedPolar : InFixedPolar (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) := by
    rw [LowBlockEstimates.block_element_low_eq_box_sum S hWithin4.pf]
    exact (LowBlockEstimates.box_sum_polar_fixed_initial (fun l => LowBlockEstimates.cone_generators_stepLevel S hWithin4.pf (LowBlockEstimates.nondegenerate_basis l)) (r + 1)).1
  exact (polar_box_smul_opposites (DigitPartitions.is_opposite_symm indexSet) ⟨hN, ⟨_, hL⟩⟩ ⟨hLowInFixedPolar, ⟨_, hLowBlockSpec⟩⟩
    (nodeShellPoint_inFixedPolar S (decreasing_profiles_descending_family hW hUo hUI) digit_coords_nondegenerate v) (ramp_point_cancels_on_steps S hW hUo hUI hWithin4 v) _).1

end PointModelSupport

open PointModelSupport in
theorem cancelsOnSteps_of_adapted (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    {u v : IntegralProjectivePoint} (huv : IntegralProjectivePoint.weightLevelSet p u ≠ IntegralProjectivePoint.weightLevelSet p v) {y : W.M.F}
    (hy : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W y) :
    Filtration2.CancelsOnSteps (point2 S U lam ι r u) (point2 S U lam ι r v) y :=
  (cancellation_and_gram_of_adapted (point_models_opposite S hW hUo hUI hWithin4 huv)
    ⟨point_model_in_fixed_polar S hW hUo hUI hWithin4 u, DigitPartitions.copySupport_on_iff.2 (point_model_supported S hW hUo hUI hWithin4 u)⟩
    ⟨point_model_in_fixed_polar S hW hUo hUI hWithin4 v, DigitPartitions.copySupport_on_iff.2 (point_model_supported S hW hUo hUI hWithin4 v)⟩ hy).1

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
