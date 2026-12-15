/- Reading edition
Builds a datum from chart data by combining projective chart existence, Čech gluing, chart
localization properties, pushout derivation extension and dual derivations of a basis.
-/

module
public import P.AbelianHeights.G.GluingCompatibleSectionsViaCech
public import P.AbelianHeights.H.HomogeneousRepresentationOfSections
public import P.AbelianHeights.H.HomogeneousKernelInIdeal
public import P.AbelianHeights.C.ChartRingLocalizationLemmas
public import P.AbelianHeights.D.DerivationPushoutExtension
public import P.AbelianHeights.E.ExistsJacobianCoordinates
public import P.AbelianHeights.D.DualDerivationsOfBasis
public import P.AbelianHeights.D.DatumFromPushoutCharts
public import P.AbelianHeights.D.DerivationCompatibilityFromGenerators
public import P.AbelianHeights.R.RankBoundMinorsVanishReduced
public import P.AbelianHeights.R.RankBoundMinorsVanish

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

theorem exists_datum_from_charts_proof : existsDatumFromCharts :=
  exists_datum_from_projective_charts local_sections_glue_of_cech chart_localization_props_hold
    derivation_pushout_preserves_adjoin exists_dual_derivations_of_basis

end ArithmeticCore.AbelianHeights2.SlotRelation
