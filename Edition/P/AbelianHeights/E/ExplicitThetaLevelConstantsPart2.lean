/- Reading edition
Turns explicit constant functions into existence statements and defines concrete Siegel,
frame, closure, zero-locus and product-span levels, proving each satisfies its interface
from stated analytic and algebraic hypotheses.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfaces
public import P.AbelianHeights.T.ThetaProductsFramesAndAuxiliaryBoundsPart2
public import P.AbelianHeights.T.ThetaJacobianLocalInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

theorem exists_reduction_constant {c : ℕ → ℝ} (h : ReducedQuadraticLowerBound c) :
    minkowskiReductionExists := fun g => ⟨c g, h g⟩

theorem exists_siegel_domain_constant {c : ℕ → ℝ} (h : SiegelReductionConstant c) : siegelReductionExists :=
  fun g => ⟨c g, h g⟩

theorem exists_frame_nonvanishing_threshold {M₁ : ℕ → ℝ → ℕ}
    (h : FrameNonvanishingThreshold M₁) : reducedFrameNonvanishing :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem exists_frame_nonvanishing_level {L : ℕ → ℕ} (h : FrameNonvanishingLevel L) :
    frameNonvanishing := fun g => ⟨L g, h g⟩

theorem exists_theta_decay_threshold {M₁ : ℕ → ℝ → ℕ} (h : ThetaNullDecayThreshold M₁) :
    reducedThetaUniformBounds := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem exists_closure_nonvanishing_level {L : ℕ → ℕ} (h : ClosureNonvanishingLevel L) :
    coneClosureCriterion := fun g => ⟨L g, h g⟩

theorem exists_zero_locus_level {L : ℕ → ℕ} (h : ZeroLocusNonvanishingLevel L) : coneFromIdealWithMonomial :=
  fun g => ⟨L g, h g⟩

theorem exists_cone_closure_level {L : ℕ → ℕ} (h : ConeClosureLevel L) :
    closureOnNonvanishingLocus := fun g => ⟨L g, h g⟩

theorem exists_cone_zero_locus_level {L : ℕ → ℕ} (h : ConeZeroLocusLevel L) :
    zeroLocusOnNonvanishingLocus := fun g => ⟨L g, h g⟩

theorem exists_cone_parametrization_level {L : ℕ → ℕ} (h : ConeParametrizationLevel L) :
    GenericPointsAreThetaValues := fun g => ⟨L g, h g⟩

theorem exists_dominant_term_threshold {K : ℕ → ℝ → ℝ} (h : DominantTermThreshold K) :
    reducedGaussianTailDomination := fun g c hc => ⟨K g c, h g c hc⟩

theorem exists_product_span_threshold {N₀ : ℕ → ℝ → ℕ} (h : ProductSpanThreshold N₀) :
    reducedThetaProductSurjectivity := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem exists_uniform_product_span_level {N₀ : ℕ → ℕ} (h : UniformProductSpanLevel N₀) :
    thetaProductSurjectivity := fun g => ⟨N₀ g, h g⟩

def siegelDomainConstant (g : ℕ) : ℝ :=
  min (reducedLowerConstant hermiteBound g) (1 / 2)

def frameLevel (g : ℕ) : ℕ :=
  2 * max (frameThreshold g (siegelDomainConstant g)) 1

def closureLevel (g : ℕ) : ℕ :=
  2 * max (decayThreshold g (siegelDomainConstant g)) 1

def zeroLocusLevel (g : ℕ) : ℕ :=
  frameLevel g * closureLevel g

def productSpanLevel (g : ℕ) : ℕ :=
  max (⌈2 * dominantTermConstant g (siegelDomainConstant g)⌉₊ + 1) 1

theorem siegel_domain_constant_spec (hH : MinkowskiProductBoundHolds) (hM : ReducedLowerBoundFromProduct)
    (hS : SiegelDomainFromReduction) : SiegelReductionConstant siegelDomainConstant :=
  hS _ symplectic_action_well_defined (hM _ hH) max_imDet_attained

theorem frame_level_spec (hH : MinkowskiProductBoundHolds)
    (hM : ReducedLowerBoundFromProduct) (hS : SiegelDomainFromReduction)
    (hR : FrameNonvanishingThresholdHolds) (hF : FrameLevelFromThreshold) :
    FrameNonvanishingLevel frameLevel :=
  hF siegelDomainConstant frameThreshold symplectic_action_well_defined
    (siegel_domain_constant_spec hH hM hS) hR
    (frame_nonvanishing_invariance_proof symplectic_action_well_defined
      (theta_transform_of_characteristic_act symplectic_action_well_defined theta_characteristic_analytic_laws
        theta_functions_spanned_by_basis theta_not_identically_zero) thetaConstant_contDiff_perturbation)

theorem closure_level_spec (hH : MinkowskiProductBoundHolds)
    (hM : ReducedLowerBoundFromProduct) (hS : SiegelDomainFromReduction) (hD : ThetaNullDecayHolds)
    (hC : ClosureLevelFromDecay) : ClosureNonvanishingLevel closureLevel :=
  hC siegelDomainConstant decayThreshold symplectic_action_well_defined (siegel_domain_constant_spec hH hM hS)
    (theta_transform_of_characteristic_act symplectic_action_well_defined theta_characteristic_analytic_laws
      theta_functions_spanned_by_basis theta_not_identically_zero) thetaConstant_contDiff_perturbation hD

theorem zero_locus_level_spec (hAnalytic30 : thetaAlgebraicDependence) (hH : MinkowskiProductBoundHolds)
    (hM : ReducedLowerBoundFromProduct) (hS : SiegelDomainFromReduction)
    (hR : FrameNonvanishingThresholdHolds) (hF : FrameLevelFromThreshold)
    (hD : ThetaNullDecayHolds) (hC : ClosureLevelFromDecay) (hI : ZeroLocusLevelFromClosure) :
    ZeroLocusNonvanishingLevel zeroLocusLevel :=
  hI _ _ (theta_ideal_property_of_regularity thetaConstant_contDiff_perturbation) hAnalytic30
    (frame_level_spec hH hM hS hR hF) thetaConstant_contDiff_perturbation
    (closure_level_spec hH hM hS hD hC) primitive_element_presentation
    generic_locus_dense
    (separable_cover_component_polynomial nonvanishing_locus_connected polynomial_of_linewise_growth)
    immersion_image_open_in_zero_locus

theorem product_span_level_spec (hH : MinkowskiProductBoundHolds) (hM : ReducedLowerBoundFromProduct)
    (hS : SiegelDomainFromReduction) (hK : DominantTermHolds)
    (hP : ProductSpanFromDominant) (hT : UniformProductSpanFromSiegel) :
    UniformProductSpanLevel productSpanLevel :=
  hT siegelDomainConstant _ symplectic_action_well_defined (siegel_domain_constant_spec hH hM hS)
    (hP _ theta_characteristic_analytic_laws theta_functions_spanned_by_basis theta_product_addition_formula2 hK)
    theta_level_transformation3

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
