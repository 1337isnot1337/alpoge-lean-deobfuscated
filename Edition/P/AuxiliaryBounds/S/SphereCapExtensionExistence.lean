/- Reading edition
Assuming band approximants exist, shows that for large enough constants every sphere cap
input admits a sphere cap extension along any compatible rescaling of the scale data.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.I.IntermediateScalingBandApproximants
public import P.AuxiliaryBounds.O.OrderedLevelCopyModuli
public import P.AuxiliaryBounds.G.GradedFamilySumSplitting
public import P.AuxiliaryBounds.R.RationalApproximationOfBoxSumsPart3
public import P.AuxiliaryBounds.O.OrderedLevelsWeightConstruction
public import P.AuxiliaryBounds.I.IndexCardinalityBoundsForSphereCaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sphere_cap_extension_exists (hH : BandApproximantExists L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ cFThreshold : ℕ, c₂ ≤ cFThreshold ∧ ∀ cF : ℕ, cFThreshold ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ sc₂ : InfiniteDepthScaling, IsCompatibleRescaling w sc sc₂ g c₂ cF →
      Nonempty (SphereCapExtension w c sc sc₂ g σ iA tA S q J X V Ps) := by
  obtain ⟨cH, hCHLower, hForLargeCF⟩ := exists_intermediate_band_approximants hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨cardThreshold, hCardThreshold⟩ := hForLargeCF cF hcF
  obtain ⟨cS, hSRel⟩ := OrderedLevels.copy_modulus_of_sphere_cap_input (L := L)
  obtain ⟨largeThreshold, hcLarge⟩ := OrderedLevels.exists_ordered_levels_vanishing_weights (L := L) cH c₂ cF
  obtain ⟨combinedOffset, hCombinedOffset⟩ := OrderedLevels.exists_threshold_approx_double_sum (L := L) cH c₂
  obtain ⟨finalThreshold, hFinalThreshold⟩ := OrderedLevels.card_index_bounds_of_sphereCapInput (L := L)
  refine ⟨max (max cardThreshold cS) (max largeThreshold (max combinedOffset finalThreshold)), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp sc₂ hBounds
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound, hInitial⟩ :=
    hCardThreshold c (by omega) w sc sc₂ g hyp.hGood14 hyp.eta hBounds
  have hSRelInst := hSRel c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp
  haveI hNeZero36 : ∀ γ : CopyIndex2 κ Ps sc.n, NeZero (copyModulus (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨hSRelInst γ⟩
  obtain ⟨thetaAux, hThetaColumns, hThetaAux, Z, pointMap, hu, hinl, hFun, hPointNondeg⟩ :=
    OrderedLevels.ordered_level_copy_modulus_estimate w g sc.T sc.n Ps q X V hyp.exists_uniform_multiplier_of_lifts
  obtain ⟨coefficients, hPartSpec, hRootMem, hFinal⟩ :=
    hcLarge c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp sc₂ hBounds sc₁ h1 h2 h3 h4 h5 hDepthExpLower h7 hAuxBound hInitial hNeZero36
  have hTransposeNondeg : Uniform2 (fun t γ => pointMap γ t) := Locality.nondegenerate_fst_of_pair hPointNondeg
  have hunif : ∀ γ, Uniform2 (pointMap γ) := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff.mp hTransposeNondeg).1
  obtain ⟨hsplit, hLeftPart, hRightPart, -⟩ := OrderedLevels.StructuralData.pointToModel_split_norm_sq coefficients pointMap hTransposeNondeg
  have hfix := OrderedLevels.StructuralData.right_part_fixed_by_aux coefficients pointMap hTransposeNondeg Z hFun
  choose y hy hy' using fun x => hFinal x (pointMap (Sum.inr x)) (hunif (Sum.inr x))
  have hRightSumEq : (coneSum Finset.univ fun i => coefficients.part (Sum.inr i) (pointMap (Sum.inr i))) =
      coneSum Finset.univ fun i => coneSum Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, hCardAux⟩ := hFinalThreshold c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp
  have hCombinedBound := hCombinedOffset c (by omega) w sc sc₂ g cF y hyp.hGood14 hBounds hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have hLeftSumEq : (coneSum Finset.univ fun α => coefficients.part (Sum.inl α) (pointMap (Sum.inl α))) = w.combinedConjugateBoxSum J X := by
    unfold Setup2.combinedConjugateBoxSum
    congr 1
    funext α
    rw [hinl α]
    exact hPartSpec α (X α)
  have hsq : norm2 (coneSum Finset.univ fun i => coefficients.part (Sum.inr i) (pointMap (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [hRightPart]
    calc ∑ i, norm2 (coefficients.part (Sum.inr i) (pointMap (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := coefficients.norm_sq_eq_weighted_step_sum (Sum.inr i) (pointMap (Sum.inr i)) (hunif (Sum.inr i))
          rwa [hBounds.1.2.1, hBounds.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := hCardAux
      _ = (sc.T ^ 4) ^ 2 := by ring
  have hTFourthNonneg : 0 ≤ sc.T ^ 4 := by have := sc.hundred_le_T; positivity
  refine ⟨{
    targetType := thetaAux
    Z := Z
    exists_uniform_multiplier_of_lifts := hu
    basePoint6 := (coneSum Finset.univ fun i => coefficients.part (Sum.inr i) (pointMap (Sum.inr i)))
    outputNode := hLeftPart
    fix := hfix
    norm_le_of_boundedBy := ?_
    approx := hRightSumEq ▸ hCombinedBound
    copyPoints := pointMap
    pointMap_inl := hinl
    pointMap_inr_factors := hFun
    nondegenerate := hPointNondeg
    Λ := coefficients
    pointMap_decomposition := ?_
    hLowerBound7 := hRootMem }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, hTFourthNonneg]
  · rw [hsplit, hLeftSumEq]

end ZeroEstimates.Field.Quantitative2.LowerBound
