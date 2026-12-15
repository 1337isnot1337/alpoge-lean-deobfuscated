/- Reading edition
Derives the hermitian finiteness statement by instantiating a general pull-back bound with
a collection of previously established component results.
-/

import P.SpecialSubvarieties.C.CountableLieAlgebrasAndMainAssembly
import P.SpecialSubvarieties.C.ConditionalZilberPinkAssembly
import P.SpecialSubvarieties.H.HermitianDomainTransferConditions
set_option autoImplicit false
namespace HermitianTransfer.BoundsAssembly
open Siegel4 ZilberPinkAssembly3

theorem bounds_pull : HermitianTransfer.FiniteIndexZilberPink := Siegel4.FiniteIndexZilberPink.bounds_pull FrameReduction.smul_up_eq_self (scheme_setting_applied ⟨⟩) ⟨coeff_norm_holds ⟨⟩, prelim_auxiliary_hypothesis ⟨⟩, block_lie_products ⟨⟩, reduced_metric_complex_bounds ⟨⟩, core_frame_statement ⟨⟩, aux_index_holds ⟨⟩,
  derived_analytic_input ⟨⟩, Siegel2.finite_translates_meeting_reduced_set2, AlgIndependence.act2⟩ (defining_matrix_height_bound5 ⟨⟩) (binary_polynomial_input ⟨⟩) FrameReduction.combined_estimates
  (uniformThetaSelfBound.closed_iff_common_zero_locus FrameReduction.smul_up_eq_self.l1 FrameReduction.smul_up_eq_self.hBlock5 (frame_product_expansion_norm_bounds ⟨⟩) (commonModelFieldGenerator.hControl5 (scheme_setting_applied ⟨⟩)) AlgIndependence.cusp_of_orders_11223 AlgIndependence.thetaZerosAsModularZeros_proved GaloisEquivThetaRatios.norm2) (embeddingDomainCorrespondence.hermitianDomain2 FrameReduction.smul_up_eq_self.l1)
  AlgIndependence.reduction_main

end HermitianTransfer.BoundsAssembly
