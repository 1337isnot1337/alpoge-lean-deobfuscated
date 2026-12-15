/- Reading edition
Deduces from distance non-expansiveness of the height-transfer reduction that reduction
does not decrease Gram inner products, yielding a squared-norm plus Gram lower bound for a
reduced box sum.
-/

module

public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}

theorem gram_le_gram_reduce (S : ImportedHeightTransferSite h c p) (x y : h.W.M.F) : pairing2 x y ≤ pairing2 (S.reduce2 x) (S.reduce2 y) := by
  have hd := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le S x y
  have h0 : 0 ≤ dist (S.reduce2 x) (S.reduce2 y) := dist_nonneg
  have hsq : dist (S.reduce2 x) (S.reduce2 y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [pairing2, ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict S x, ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict S y]
  linarith

theorem norm_sq_add_gram_le_gram_reduce_box (S : ImportedHeightTransferSite h c p) (u v : h.W.M.F) :
    norm2 u ^ 2 + pairing2 u v ≤ pairing2 (S.reduce2 (u ⊞₂ v)) (S.reduce2 u) := by
  have h1 := gram_le_gram_reduce S (u ⊞₂ v) u
  rw [AuxiliaryTheory.MetricCone.inner_comm (u ⊞₂ v) u, AuxiliaryTheory.MetricCone.MetricCone2.gram_box_self_right] at h1
  exact h1

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds

end
