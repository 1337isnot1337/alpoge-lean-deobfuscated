/- Reading edition
Constructs a full limit model from a limit-construction structure by taking an ultralimit
along the hyperfilter on natural numbers.
-/

module

public import P.Auxiliary.L.LimitModelsOfPartitionPaths
public import P.Auxiliary.W.WeightedCopiesPowerInvariance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem LimitConstruction.limitConstruction_full_nonempty (P : LimitConstruction) : Nonempty Full2 := by
  obtain ⟨W, hW, hWSpec⟩ := exists_transform_power_invariant
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_limit_functionals W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.transform_limit_bound h hW).exists_measurable_rep chainClosure_reachable
  obtain ⟨hConstruction, hSumBound14⟩ := hWSpec P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.transform_limit_bound h hW, r, gen, hl.abelianProd h hW r, hl.add h hW r, hl.lift h hW r,
    hl.dist_lift h hW r⟩, hl.exists_gaussian_dim h hW r, hConstruction, hSumBound14⟩⟩
end AuxiliaryTheory
