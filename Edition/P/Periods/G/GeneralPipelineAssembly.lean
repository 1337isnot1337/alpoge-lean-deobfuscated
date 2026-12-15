/- Reading edition
Assembles all proven intermediate statements into the general estimate bundle and derives
the final height bound statement from it.
-/

import P.Periods.E.EightfoldSymplecticRetractionPart2
import P.Periods.R.RetractionTransfersTorsionProperties
import P.Periods.P.PackedMaskComparison
import P.Periods.F.FixedFieldOfTorsionKernel
import P.Periods.C.CoverTorsionGaloisProperties
import P.Periods.T.ThetaAdditionCertificate
import P.Periods.D.DenominatorClearingByHouse
import P.Periods.T.ThetaCharacteristicDependence
import P.Periods.M.MinimalSeparableThetaRelation
import P.Periods.I.IntegralArrayFromHeightEstimates
import P.Periods.S.ShiftedNormDenominatorAssembly
import P.Periods.G.GenericThetaPointSelection
import P.Periods.D.DiscriminantAndConstantBounds

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

theorem rounding_balance_identity : ScaledLevelEstimates :=
  ⟨exists_eightfold_retraction, retraction_transfers_properties, packed_masks_match, torsion_field_descent_holds, cover_torsion_properties, addition_certificate_holds, clear, independent_chars_exist,
    separable_relation_exists, integral_array_of_height_bounds, exists_shift_large_norm_denominator, generic_point_statement_holds, main_of_components6⟩

theorem integral_thue_of_pipeline : MainTheorem :=
  rounding_balance_identity.integral_thue_of_pipeline

end PeriodLatticeRealization.UniformExplicitBoundsForm
