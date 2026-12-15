/- Reading edition
Bounds the change in a reduced Gram pairing using a distance estimate after adding a
common filtration and cancellation hypotheses involving its opposites.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.Zeta.O.OppositeFiltrationReductionLaws

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.CancellationComparison
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem gram_reduce_le_add_norm_mul_dist {u u' u'' α β β' : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u')
    (hu'' : Quantitative2.InAdaptedPathRange h u'') (hSumZero4 : Filtration2.IsOpposite u u') (hDisjoint9 : Filtration2.IsOpposite u u'') (hα : Filtration2.CancelsOnSteps u u' α)
    (hβ' : Filtration2.CancelsOnSteps u u' β') (hβ : Filtration2.CancelsOnSteps u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    pairing2 (S.reduce2 α) (S.reduce2 β) ≤ pairing2 (S.reduce2 α) (S.reduce2 β') + norm2 α * o := by
  obtain ⟨-, -, hb⟩ := OppositeReductionProperties.reduce_preserves_cancel_gram_box S hu hu'' hDisjoint9 hβ
  obtain ⟨bWitness, -, hb'⟩ := OppositeReductionProperties.reduce_preserves_cancel_gram_box S hu hu' hSumZero4 hβ'
  obtain ⟨hka, -, -⟩ := OppositeReductionProperties.reduce_preserves_cancel_gram_box S hu hu' hSumZero4 hα
  have hr' := OppositeReductionProperties.isOpposite_reduce S hu hu' hSumZero4
  have hd' : dist (S.reduce2 (β ⊞₂ u)) (S.reduce2 (β' ⊞₂ u)) ≤ o := (ReductionData6.reduceFiltration_dist_le S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : pairing2 (S.reduce2 β ⊞₂ S.reduce2 u) (S.reduce2 α) - pairing2 (S.reduce2 β' ⊞₂ S.reduce2 u) (S.reduce2 α) ≤
      dist (S.reduce2 β ⊞₂ S.reduce2 u) (S.reduce2 β' ⊞₂ S.reduce2 u) * norm2 (S.reduce2 α) :=
    ZeroEstimates.inner_sub_le_norm_mul_dist (S.reduce2 β ⊞₂ S.reduce2 u) (S.reduce2 β' ⊞₂ S.reduce2 u) (S.reduce2 α)
  have hn : norm2 (S.reduce2 α) = norm2 α := (ReductionData6.degree_reduce S.res α).2
  have h2 : pairing2 (S.reduce2 α) (S.reduce2 β' ⊞₂ S.reduce2 u) = pairing2 (S.reduce2 α) (S.reduce2 β') + pairing2 (S.reduce2 α) (S.reduce2 u) :=
    hr'.inner_box_left_of_compatible bWitness hka
  have h3 : pairing2 (S.reduce2 α) (S.reduce2 β) + pairing2 (S.reduce2 α) (S.reduce2 u) ≤ pairing2 (S.reduce2 α) (S.reduce2 β ⊞₂ S.reduce2 u) :=
    MetricCone.inner_box_left_of_compatible (S.reduce2 α) (S.reduce2 β) (S.reduce2 u)
  have h4 : dist (S.reduce2 β ⊞₂ S.reduce2 u) (S.reduce2 β' ⊞₂ S.reduce2 u) * norm2 α ≤ o * norm2 α :=
    mul_le_mul_of_nonneg_right hd' (normOf_nonneg α)
  rw [inner_comm (S.reduce2 β ⊞₂ S.reduce2 u), inner_comm (S.reduce2 β' ⊞₂ S.reduce2 u), hn] at h1
  linarith

end ZetaTheory.ImportedHeightTransferSite.CancellationComparison
