/- Reading edition
Proves an algebraic independence witness statement for coordinate functions at points with
nonvanishing coordinate. It then combines it with other components to establish the
existence of bounded integer polynomial cuts.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.SpecialSubvarieties.T.ThetaRatioRelationsAndChartEquations

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem algebraic_independence_witness : K.genericThetaIndependence := fun _ _ _ tau _ _ hτ h0 =>
  (GrowthBounds.Q.gen (ZilberPinkAssembly3.block_lie_products ⟨⟩) (ZilberPinkAssembly3.aux_index_holds ⟨⟩) (ZilberPinkAssembly3.binary_polynomial_input ⟨⟩) (ZilberPinkAssembly3.defining_matrix_height_bound5 ⟨⟩)
    (ZilberPinkAssembly3.lie_domain_algebraicity2 ⟨⟩) (ZilberPinkAssembly3.galois_height_input ⟨⟩) tau.grading_rep tau.is_galois_of_algebraic_alg_closed hτ h0).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem polynomial_cut_statement_holds : BoundedThetaChartEquations :=
  K.polynomial_cut_statement_holds uniformThetaBounds_holds GrowthBounds.combined_hypotheses.cut algebraic_independence_witness (key_consistency ⟨⟩) (mumford_tate_algebra ⟨⟩) (optimal_height_comparison ⟨⟩) (optimal_polynomial_relation_input ⟨⟩) (optimal_special_closure ⟨⟩)
    (optimal_infinitesimal_action_minors ⟨⟩)

end ZilberPink3.J
