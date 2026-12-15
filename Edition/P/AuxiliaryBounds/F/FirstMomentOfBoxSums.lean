/- Reading edition
Shows that the first moment is additive over finite box sums, that centering leaves zero
moment elements fixed, and that mixed rows of local partitions have zero first moment.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem firstMoment_finsetBoxSum2 {h : LocalExpansionData L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (coneSum s p).mean2 = ∑ i ∈ s, (p i).mean2 := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem center_eq_self_of_firstMoment_zero {h : LocalExpansionData L} {y : h.W.M.F} (hm : y.mean2 = 0) : y.center2 = y := by
  have h1 : dist y.center2 y = |y.mean2| := by
    rw [dist_comm]
    exact EffectiveMixedShimuraModelForm.FiltrationApproximation.dist_centered_eq_abs_first_moment (by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem firstMoment_mixRows {h : LocalExpansionData L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (ZeroEstimates.mixRows h.W Z t).mean2 = 0 := by
  unfold ZeroEstimates.mixRows
  rw [firstMoment_finsetBoxSum2]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Filtration2.degree_smul, ZeroEstimates.firstMoment_partitionElement h.W (hL j), mul_zero]

end ZeroEstimates.Field.Quantitative2
