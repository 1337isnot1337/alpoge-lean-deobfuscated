/- Reading edition
For prime ℓ with an adapted realization of Z.Δ ℓ, Z.Δ ℓ = Z.J on adapted pairs for
all ϑ. Proves SatisfiesHingeLaw and equates upper-ray span growth to columnSpan size.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
import P.Auxiliary.U.UpperRayGrowthAndDimension

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2
variable (Z : Full2)

theorem delta_pair_eq_J {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)) {x x' :
    PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted)
    (hx' : x'.IsFinitelyAdapted) (ϑ : ℝ) : Z.Δ ℓ (PathScheme.pairOfPaths x x' ϑ) = Z.J (PathScheme.pairOfPaths x x' ϑ) := by
  rcases le_total 0 ϑ with hThetaSign | hThetaSign
  · exact SchemeComparison.delta_pair_eq_J_of_nonneg Z hℓ R hx hx' hThetaSign
  · rw [SchemeComparison.pair_swap_neg_shift (Z.model.primeDefects.prime_functional_axioms ℓ hℓ) hx hx',
      SchemeComparison.pair_swap_neg_shift Z.model.functional_axioms hx hx',
      SchemeComparison.delta_pair_eq_J_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 hThetaSign)]
theorem satisfiesHingeLaw_delta_of_realization {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)) :
    SatisfiesHingeLaw PartitionPath.IsFinitelyAdapted (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.delta_pair_eq_J hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem upperRay_span_growth_eq_columnSpan_dim {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ))
    {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → PartitionPath CoordSlot) (b : κ → ℝ) (hx : ∀ i, (x i).IsFinitelyAdapted) :
    R.T.growthRate (R.T.saturation (SubmoduleModel.Sub.matrixCombination v fun i => R.upperRay (x i) (b i))) =
      FiniteRankModel.relativeDimension (columnSpan v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [SchemeComparison.upperRayGrowthProfile, SchemeComparison.columnSpanProfile, zero_add,
      columnSpan_eq_span_cast] using SchemeComparison.growthProfile_zero_eq_dimProfile_zero Z hℓ R
      (Z.satisfiesHingeLaw_delta_of_realization hℓ R) v hx b

end Full2

end AuxiliaryTheory
