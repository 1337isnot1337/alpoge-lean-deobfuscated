/- Reading edition
Takes one combined statement built from many intermediate results and extracts several
consequences from it. These include the section identities, the degree formula and the
rank formula for pluricanonical sections.
-/

import P.SurfaceInequalities.F.FinitePlacesAndValuationSubrings
import P.SurfaceInequalities.F.FiniteGenerationViaLinearIndependence
import P.SurfaceInequalities.E.EmbeddingNormGaugeProperties
import P.SurfaceInequalities.A.AtlasFinitenessFromSchemeInputs
import P.SurfaceInequalities.D.DegreeUnderBaseChange
import P.SurfaceInequalities.L.LogDerivativeIntegralityOverDVR
import P.SurfaceInequalities.F.FinrankOfDifferentialSpans
import P.SurfaceInequalities.G.GaugeFromMassInputProof
import P.SurfaceInequalities.L.LatticeIndexDeterminantHeightShift
import P.SurfaceInequalities.M.MinimalProductConstantOfNorms
import P.SurfaceInequalities.I.IntegralityOfNormalizedModels
import P.SurfaceInequalities.C.ComplexPointsAndEmbeddingMass
import P.SurfaceInequalities.F.FiniteMassOfIntegralForms
import P.SurfaceInequalities.F.FlatTensorIntersectionAndPoles
import P.SurfaceInequalities.U.UnimodularSectorStepProof
import P.SurfaceInequalities.D.DifferentialBasesOfFunctionFields
import P.SurfaceInequalities.P.PluricanonicalSectionLattice
import P.SurfaceInequalities.G.GlobalSectionsInputDerivation
import P.SurfaceInequalities.G.GlobalSectionsAsLocalLatticeIntersection
import P.SurfaceInequalities.P.PushoutEmbeddingTransfer
import P.SurfaceInequalities.C.ComplexEmbeddingCompatibility
import P.SurfaceInequalities.L.LocalPoleApproximationAssembly
import P.SurfaceInequalities.A.AlternatingMapDeterminantSpans

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

theorem scheme_estimates_of_inputs (k : GaloisBasis) : SchemeEstimates :=
  have int := integral_normalization_proof k
  have hIntFacts := ChartDifferentials k int
  have hIntAux := atlas_finiteness_input_proof k int
  have hSectionInput4 := log_derivative_integrality_proof k
  have sec := local_section_lattice_proof k finite_places_valuation_correspondence hSectionInput4
  have hSecBound := scaled_periods_bound_proof k sec (differential_basis_exists2 k) (large_defect_reduction_proof k.toSchemeInputs2)
  have ind := lattice_index_height_proof finite_places_valuation_correspondence
  have hValBound := gauge_from_mass_input_proof k (FiniteMassBound k.toSchemeInputs2) (PeriodGaugeProperties k.toSchemeInputs2)
  have hSectionAux4 := PluricanonicalLattice k int hIntFacts hIntAux sec
  ⟨k, height_equivalence_input_holds k finite_places_valuation_correspondence, embedding_compatibility_proof finite_places_valuation_correspondence hValBound (base_change_embedding_proof k),
    local_pole_approximation_assembly finite_places_valuation_correspondence hSecBound (base_change_section_lattice_proof k hSectionInput4 (local_pole_approximation_proof k.toSchemeInputs2 finite_places_valuation_correspondence) sec) ind hValBound minProd_properties (base_change_embedding_proof k), hSectionAux4, hSecBound, ind,
    lattice_determinant_proof finite_places_valuation_correspondence ind, hValBound, minProd_properties, CurvePointMass k.toSchemeInputs2, section_rank_proof k, global_sections_input_proof k int hIntFacts hIntAux sec hSecBound hSectionAux4⟩

theorem section_identities (k : GaloisBasis) : SectionIdentities2 := (scheme_estimates_of_inputs k).section_identities

theorem edge_expansion_corollary (k : GaloisBasis) : FrameDegreeProperties := frame_degree_properties (scheme_estimates_of_inputs k)

theorem degree_formula (k : GaloisBasis) : DegreeFormula := FrameDegreeComparison (scheme_estimates_of_inputs k)

theorem section_rank_formula (k : GaloisBasis) : RankEq2 := frame_degree_base_change (scheme_estimates_of_inputs k)

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
