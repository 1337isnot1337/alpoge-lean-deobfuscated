/- Reading edition
Shows any limit construction yields full data, using an auxiliary witness and a
nonprincipal ultrafilter on ℕ that refines the cofinite filter.
-/

module

public import P.Auxiliary.L.LimitFunctionalAndGaussianPairs
public import P.Auxiliary.C.CopyInvariantLimitTransforms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem LimitConstruction.limitConstruction_full_nonempty (P : LimitConstruction) : Nonempty Full2 := by
  obtain ⟨W, hW, pow⟩ := exists_transform_power_invariant
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_limit_functionals W (hyperfilter ℕ)
  have h := hl.isModelIff h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.exists_measurable_rep finite_support_chain_closure
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.abelianProd h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.dist_lift h𝒰 hW r⟩,
    hl.exists_gaussian_dim h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end AuxiliaryTheory
