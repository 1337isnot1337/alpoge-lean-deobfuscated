/- Reading edition
Bounds the Gram pairing of an embedded centered filtration and a centered filtration
supported away from zeroth copies using the first filtration’s fixed projection norm.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.Z.ZeroVolumeRayGeometry
public import P.Zeta.E.EquivarianceOfShiftedLatticeRays
public import P.Zeta.E.EquivariantReductionFromLowerLifts
public import P.Zeta.C.CanonicalEmbeddingConstruction
public import P.Zeta.C.CopyZeroPermutationEmbedding
public import P.Zeta.E.EmbeddedGramBoundsViaFixedProjection

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.FixedProjectionPairings

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem neg_norm_mul_le_gram_of_centered (h : Ext L) {y z : h.W.M.F} (hy : y.mean2 = 0) (hz : HasZeroFirstMoment z) {J : Finset CoordSlot}
    (hIndexJ : AvoidsZeroDirection J) (hzJ : SupportedOn J z) :
    -(norm2 (fixedProj y) * norm2 z) ≤ pairing2 ((permutingSymmetry h).φ y) z :=
  neg_fixedProj_norm_mul_le_gram h hIndexJ hzJ y

end ZetaTheory.ScalarExtensionEquiv.FixedProjectionPairings
