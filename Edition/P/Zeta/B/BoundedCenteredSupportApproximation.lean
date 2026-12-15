/- Reading edition
Approximates a filtration of first moment zero arbitrarily closely by bounded filtrations
with first moment zero supported on the same finite index set.
-/

module

public import P.Zeta.S.ShiftedHeightTransferSiteConstruction
import P.ZeroEstimates.I.IteratedTruncationHeightBound
import P.ZeroEstimates.A.AdjustedHeightSupportLemmas
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart2
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.CenteredSupportApproximation

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_truncate_rep_stepsIn (h : Ext L) {z : h.W.M.F} (hz : z.mean2 = 0) {J : Finset CoordSlot} (hIndexJ : SupportedOn J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, HasZeroFirstMoment z' ∧ IsBoundedStep2 z' ∧ SupportedOn J z' ∧ dist z z' ≤ ε := by
  have hm : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.truncate2 A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((AuxiliaryTheory.Filtration2.FiltrationCalculus.tendsto_truncate z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.truncate2 A).center2, Filtration2.degree_truncation hm _, ⟨A + |(z.truncate2 A).mean2|, ?_⟩, ?_, ?_⟩
  · have hr := (AuxiliaryTheory.PrimeCoordinates.isBoundedBy_truncate A z).translate2 (-(z.truncate2 A).mean2)
    rw [abs_neg] at hr
    exact hr
  · exact ZeroEstimates.Field.PointDataLemmas.supportedOn_centered (ZeroEstimates.Field.TruncationLemmas.GridEstimates2.supported_on_truncate hIndexJ A)
  · have h1 := Filtration2.dist_sq_eq_truncation_add_degree hm z (z.truncate2 A).center2
    have h2 := Filtration2.dist_sq_eq_truncation_add_degree hm z (z.truncate2 A)
    rw [Filtration2.truncation_idempotent hm, Filtration2.degree_truncation hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.truncate2 A).center2 ^ 2 ≤ dist z (z.truncate2 A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.truncate2 A).mean2)]
    nlinarith [dist_nonneg (x := z) (y := (z.truncate2 A).center2), dist_nonneg (x := z) (y := z.truncate2 A)]

end ZetaTheory.ScalarExtensionEquiv.CenteredSupportApproximation
