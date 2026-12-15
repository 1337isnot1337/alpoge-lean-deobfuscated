/- Reading edition
Shows that points from tables vanishing on the window, and corrections adapted to the
initial coordinate copy, cancel on steps between the tail part and the block filtration.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.L.LevelOneBlockGramNonnegativity
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.CoordinateModels.L.LowBlockFiltrationEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → IntegralProjectivePoint}
theorem cancels_on_steps_of_vanishing_table (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : IntegralProjectivePoint) :
    Filtration2.CancelsOnSteps (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (nodeShellPoint S 1 a (levelOneValues ι r) w) := by
  have hZeroSuccBound := (S.tail_props (ι := ι) hWithin4 0 (r + 1)).1
  have h1 := ZetaTheory.LevelOneGramNonneg.gram_vanishing_block_nonneg S (ι := ι) hWithin4 ha haU w
  have h2 := ZetaTheory.LevelOneGramNonneg.gram_tail_part_nonneg_of_vanish_on S (ι := ι) hWithin4 ha haU w
  have h3 := hZeroSuccBound.inner_add_inner_nonpos (nodeShellPoint S 1 a (levelOneValues ι r) w)
  refine Filtration2.CancelsOnSteps.symm ?_
  rw [hZeroSuccBound.compatible_iff_inner_add_eq_zero]
  change 0 ≤ pairing2 (nodeShellPoint S 1 a (levelOneValues ι r) w) _ at h1 h2
  linarith

theorem cancels_on_steps_of_adapted_copy (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    {y : W.M.F} (hy : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W y) :
    Filtration2.CancelsOnSteps (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) y := by
  obtain ⟨indexSet, hN, hL⟩ := S.tail_props (ι := ι) hWithin4 0 (r + 1)
  have hLowBlockSpec : SupportedOn (initialCoordSet (p ^ (0 + 1)) ι (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) :=
    LowBlockEstimates.block_element_supported_initial S hWithin4.pf le_rfl
  have hLowInFixedPolar : InFixedPolar (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) := by
    rw [LowBlockEstimates.block_element_low_eq_box_sum S hWithin4.pf]
    exact (LowBlockEstimates.box_sum_polar_fixed_initial (fun l => LowBlockEstimates.cone_generators_stepLevel S hWithin4.pf (LowBlockEstimates.nondegenerate_basis l)) (r + 1)).1
  exact (cancellation_and_gram_of_adapted (DigitPartitions.is_opposite_symm indexSet) ⟨hN, DigitPartitions.copySupport_on_iff.2 hL⟩ ⟨hLowInFixedPolar, DigitPartitions.copySupport_on_iff.2 hLowBlockSpec⟩ hy).1

end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
