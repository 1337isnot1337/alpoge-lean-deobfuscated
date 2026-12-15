/- Reading edition
Shows the zero locus of theta data is representable at a positive level formed by
multiplying a base level with doubled and quadrupled bounds, assuming interpolation and
comparison inputs.
-/

module
public import P.AbelianHeights.T.ThetaLevelStepInterfacesPart2
public import P.AbelianHeights.T.ThetaIdealPrimalityFromSmoothness
public import P.AbelianHeights.T.ThetaSeriesJointSmoothness
public import P.AbelianHeights.T.ThetaConstantSmoothInPeriod
public import P.AbelianHeights.P.PrimitiveElementPresentationExists
public import P.AbelianHeights.G.GenericLocusDenseInVariety
public import P.AbelianHeights.L.LocalRootBranchesOfMonicFamilies
public import P.AbelianHeights.P.PolynomialNonvanishingLocusConnected
public import P.AbelianHeights.L.LinewisePolynomialGrowthRigidity
public import P.AbelianHeights.I.ImmersionImageOpen
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
public import P.AbelianHeights.T.ThetaSymplecticTransformationAssembly
public import P.AbelianHeights.L.LevelTwoThetaNonvanishing

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private lemma zero_locus_level_bound_pos {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < zeroLocusLevelBound L B B' g := by
  unfold zeroLocusLevelBound
  positivity

theorem zero_locus_level_representation : ZeroLocusLevelRepresentation := by
  intro hAssump hC hI hComparison20 L B B' c hL hc hB hB' g
  refine ⟨zero_locus_level_bound_pos (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (smoothness_implies_ideal_prime_proof thetaSeries_contDiff_joint) hComparison20
    thetaConstant_contDiff_perturbation thetaSeries_contDiff_joint primitive_element_presentation
    generic_locus_dense
    (separable_cover_component_polynomial nonvanishing_locus_connected polynomial_of_linewise_growth)
    immersion_image_open_in_zero_locus g M hM ((hL g).2 M hM hL')
    (hAssump symplectic_action_well_defined theta_symplectic_transformation thetaSeries_contDiff_joint g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC symplectic_action_well_defined theta_symplectic_transformation thetaSeries_contDiff_joint
      level_two_theta_nonvanishing g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end ArithmeticCore.AbelianHeights2
