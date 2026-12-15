/- Reading edition
Assembles the quantitative Zilber–Pink statement from the theta analytic, product,
zero-comparison, and Galois-equivalence inputs, and records the top-level hypothesis
bundle.
-/

import P.SpecialSubvarieties.T.TopLevelAssemblyLemmas
import P.SpecialSubvarieties.U.UniformDimensionWitnessFromNoetherian
import P.SpecialSubvarieties.C.CongruenceLevelNormalization
import P.SpecialSubvarieties.E.EmbeddingDomainCorrespondenceProof
import P.SpecialSubvarieties.Z.ZilberPinkDependencyAssembly

set_option autoImplicit false
namespace Siegel4.FrameReduction
open Siegel2 ZilberPinkAssembly3

theorem smul_up_eq_self : Top.IsTrivialOn := by
  refine ⟨coeff_norm_holds ⟨⟩, prelim_auxiliary_hypothesis ⟨⟩, local_uniformization2 ⟨⟩, block_lie_products ⟨⟩, lie_domain_transport_by_iso ⟨⟩, aux_index_holds ⟨⟩, auxiliary_scheme_statement ⟨⟩, lie_domain_algebraicity2 ⟨⟩, lie_algebraic_input ⟨⟩,
    theta_height_parallelogram_bounds4 ⟨⟩, approximate_quadratic_form_principle2 ⟨⟩, height_bridge_theta_consequence ⟨⟩, fun g => ?_⟩
  obtain ⟨c, hc, hCSpec⟩ := preliminary_consequence_input ⟨⟩ g
  obtain ⟨M₀, h₀, h⟩ := ((((atypical_assembly ⟨⟩ g).conj2 (atypical_reduction ⟨⟩ g)).conj2 (analytic_uniformization_holds ⟨⟩ g)).conj2 (count_consequence ⟨⟩ g c hc)).conj2
    (main_theorem9 ⟨⟩ g)
  refine ⟨M₀, h₀, fun M m1 hMCondition => ?_⟩
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, c', k, hk⟩ := h M m1 hMCondition
  have hs := galois_height_input ⟨⟩ g _ 𝒯 l ga
  have hm := defining_matrix_height_bound5 ⟨⟩ g _ 𝒯 l
  refine ⟨𝒯, l, (combined_primary_estimate ⟨⟩ _ _ _ _ _ hm).1, (dyadic_theta_dependence4 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs).1,
    height_bridge_main_estimate ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs ⟨c', k, fun d p hp hd => ?_⟩ (valuation_matrix_bounds4 ⟨⟩ g _ 𝒯 c l as hc hCSpec co)⟩
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
  exact ⟨n, h4, (((lie_algebraic_input ⟨⟩ g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

theorem combined_estimates : LevelCongruenceNormalizes := LevelCongruenceNormalizes.combined_estimates (preliminary_consequence_input ⟨⟩) (base_axiom_input ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (atypical_estimates ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (block_lie_products ⟨⟩) (lie_domain_transport_by_iso ⟨⟩)

theorem quantitative_of_components (hControl5 : commonModelFieldGenerator) (cusp_of_orders_11223 : ThetaModularProducts) (thetaZerosAsModularZeros_proved : ThetaZerosAsModularZeros) (norm2 : GaloisEquivThetaRatios) : Quantitative2 :=
  Top.eq_top_of_base_and_generator_mem smul_up_eq_self combined_estimates thetaZerosAsModularZeros_proved norm2 (uniformThetaSelfBound.closed_iff_common_zero_locus smul_up_eq_self.l1 smul_up_eq_self.hBlock5 (frame_product_expansion_norm_bounds ⟨⟩) hControl5 cusp_of_orders_11223 thetaZerosAsModularZeros_proved norm2) (embeddingDomainCorrespondence.hermitianDomain2 smul_up_eq_self.l1) (uniformDimensionWitnessBound.uniform_dimension_bound_of_noetherian smul_up_eq_self.n1)

end Siegel4.FrameReduction
