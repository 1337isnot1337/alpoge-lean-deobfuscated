/- Reading edition
Combines weighted pairing continuity and norm estimates to bound an admissible defect
expression for local data supported on two disjoint sets of primes.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.ZeroEstimates.S.ScaledFiltrationPairingBounds
public import P.AuxiliaryBounds.R.RenamingSupportsAndAdjustedDegrees
public import P.AuxiliaryBounds.G.GridApproximationWithSmallProjection
public import P.AuxiliaryBounds.L.LocalStagePairingEstimates
public import P.AuxiliaryBounds.D.DisjointSupportHeightChain
public import P.ZeroEstimates.D.DefectErrorTermBounds
public import P.AuxiliaryBounds.S.SupportedLocalFixedDecomposition
public import P.AuxiliaryBounds.G.GridDiscretizationOfFinitePoints
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.Auxiliary.C.CatZeroProjectionProperties
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.C.ConvolutionDefectGridSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

namespace SplitSupportEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem mono49 {𝔏 : Type} [CompleteValuedLattice 𝔏] {y : Filtration2 𝔏} {δ R S : ℝ} (hy : GridBounded y δ R) (hRS : R ≤ S) :
    GridBounded y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem prime_weight_nonneg (p : Place2 L) : 0 ≤ h.logPrimeWeight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem norm_projection_le_dist_of_in_fixed_polar {u v : h.W.M.F} (hWitness : InFixedPolar v) : norm2 (fixedProj u) ≤ dist u v := by
  have hl := (CompleteCATZeroSpace.lipschitz_proj ((globally_fixed_closed_subcone (X := h.W.M.F)).1.closed_convex_nonempty (globally_fixed_closed_subcone (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : fixedProj v = 0 := (fixed_polar_iff_fixed_proj_eq_zero v).mp hWitness
  unfold norm2
  rw [← h0]
  simpa [fixedProj] using hl

theorem norm_box_le_add (x y : h.W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have := dist_box_eq_of_compatible x y (0 : h.W.M.F) 0
  simpa only [norm2, box_zero] using this

open Classical in
theorem weighted_sum_le_add_dist_bound (ν : h.LocalPointData) (s : Finset (Place2 L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.logPrimeWeight p * (h.stageFactor p).b u (ν.n p) ≤
      ∑ p ∈ s, h.logPrimeWeight p * (h.stageFactor p).b u' (ν.n p) + D * ∑ p ∈ s, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.stageFactor p).b u (ν.n p) - (h.stageFactor p).b u' (ν.n p))
  have h2 := abs_sub_b_le_dist_mul_dist h p u u' (ν.volume3 p)
  have h3 : dist u u' * dist (ν.n p) ImportedChain.o ≤ D * dist (ν.n p) ImportedChain.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.stageFactor p).b u (ν.n p) ≤ (h.stageFactor p).b u' (ν.n p) + D * dist (ν.n p) ImportedChain.o := by linarith
  calc h.logPrimeWeight p * (h.stageFactor p).b u (ν.n p)
      ≤ h.logPrimeWeight p * ((h.stageFactor p).b u' (ν.n p) + D * dist (ν.n p) ImportedChain.o) :=
        mul_le_mul_of_nonneg_left h4 (prime_weight_nonneg h p)
    _ = h.logPrimeWeight p * (h.stageFactor p).b u' (ν.n p) + D * (h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) := by ring

end SplitSupportEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

set_option maxHeartbeats 800000 in
open Classical in
theorem split_support_defect_bound {supportedSet : ℝ} {m0 : ℕ} (hL : BoxEstimates h supportedSet m0) {Γ Δ : Type} {W₀ : SampleDomain → Γ} {Z : SampleDomain → Δ}
    (hW : Loc W₀) (hDataZ : Loc Z) (hIndep41 : Indep W₀ Z) {I₀ J₀ : Finset CoordSlot}
    (hWDepends2 : DependsOn W₀ (I₀ : Set CoordSlot)) (hZDepends2 : DependsOn Z (J₀ : Set CoordSlot)) (hIJ : Disjoint I₀ J₀) (ν : h.LocalPointData) {P₁ P₂ : Finset (Place2 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : Place2 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.stageFactor p).nu2 (t p))
    (ht : ∀ p ∈ ν.supp, InFixedPolar (t p) ∧ InAdaptedPathRange h (t p) ∧ Invariant2 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (hFirstMomentZero13 : F'.mean2 = 0) (hFPolar2 : InFixedPolar F')
    (hFFixed2 : Invariant2 W₀ F') {Λ : ℝ} (hΛ : norm2 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : FinitelySupported y) (hDistLe25 : dist y ŷ ≤ E)
    (hYHatPolar : InFixedPolar ŷ) (hYHatMomentZero : ŷ.mean2 = 0) (hYHatFixed : Invariant2 W₀ ŷ) (hU : h.adjustedD ν y ≤ U)
    (hSPolar : InFixedPolar S) (hS0 : S.mean2 = 0) (hSFixed : Invariant2 Z S)
    (hSApprox2 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ FinitelySupported S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ FinitelySupported f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (hKappaLeOne : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.logPrimeWeight p * (h.stageFactor p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.logPrimeWeight p * (a * (pairing2 (ŷ ⊞₂ S) F' + norm2 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * supportedSet ^ 3 * R * Real.log (100 * supportedSet * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * supportedSet * (E + κ) * h.supportWeight ν := by
  obtain ⟨S₁, hS₁, hSOneAux, hSOneSpec⟩ := hSApprox2
  obtain ⟨f, hf, hff, hFSpec⟩ := hFa
  have hc : 100 ≤ supportedSet := hL.hundred
  have hc0 : 0 ≤ supportedSet := by linarith
  obtain ⟨δ, hDeltaEq⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := hDeltaEq ▸ div_pos hκ hX
  have hDeltaMulEqKappa : δ * (10 * (B + B₁ + 3)) = κ := by rw [hDeltaEq]; field_simp
  have hThirtyDeltaLeKappa : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have hDeltaLeKappaDiv : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hSixDeltaLeKappaDiv : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ supportedSet * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', hMemW, hDepAux, hIEq, hIf, hFConclusion⟩ := exists_renamings_disjoint_supports h hWDepends2 hZDepends2 hIJ hyf hff hSOneAux
  have hy' := is_rat_smul h hy g
  have hf' := is_rat_smul h hf g
  have hGPrimeSpec := is_rat_smul h hS₁ g'
  obtain ⟨y₁, yIndexSet, hYIndicesDisjointJ, hYOneSpec, my, hYOneSupported, hYOneAux, hYOneBound2, -, hYOneConclusion⟩ := exists_grid_approx_small_fixed_proj h hL (I₀ := J) hy' hIEq hδ hδ1 hR
  obtain ⟨f₁, fIndexSet, hFIndicesDisjointJ, hFOneSpec, hFOneCondition, hFOneSupported, pf, hFOneBound, htf, -⟩ := exists_grid_approx_small_fixed_proj h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, hSZero, hSZeroAux, hSZeroSpec, hSZeroCondition, hSZeroConclusion⟩ :=
    GridDiscretization.exists_gridBounded_approx h.toExt (R' := R + 2) hδ hGPrimeSpec.fin hGPrimeSpec.range (by linarith) hFConclusion
  have hUnionDisjointJ : Disjoint (I ∪ yIndexSet ∪ fIndexSet) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', hYIndicesDisjointJ⟩, hFIndicesDisjointJ⟩
  obtain ⟨cellAssignment, hAssignment, hAssignmentAux, ⟨weights, hInvariant, hNonempty⟩, hAssignmentSpec, -, hAssignmentConclusion⟩ :=
    hL.localBound6 S₀ (2 * supportedSet * R + 4) B κ δ J (I ∪ yIndexSet ∪ fIndexSet) hSZero (SplitSupportEstimates.mono49 hSZeroAux (by linarith))
      hSZeroSpec (hSZeroCondition.trans hGPrimeSpec.ht) hUnionDisjointJ (by linarith) hB hκ hKappaLeOne hδ hDeltaLeKappaDiv
  have hYOneSupportedUnion : SupportedOn (I ∪ yIndexSet ∪ fIndexSet) y₁ :=
    hYOneSupported.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hFOneSupportedUnion : SupportedOn (I ∪ yIndexSet ∪ fIndexSet) f₁ :=
    hFOneSupported.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : SupportedOn (I ∪ yIndexSet ∪ fIndexSet) (y₁ ⊞₂ f₁) := (supported_on_closed_subcone _).1.box _ hYOneSupportedUnion _ hFOneSupportedUnion
  have fx : h.isFiniteBasic (y₁ ⊞₂ f₁) := h.toExt.is_finite_basic_box hYOneSpec hFOneSpec
  have hBoxDeltaBound : GridBounded (y₁ ⊞₂ f₁) δ (2 * supportedSet * R + 4) := by
    have := GridBounded.box hδ my hFOneCondition
    rwa [show supportedSet * R + 2 + (supportedSet * R + 2) = 2 * supportedSet * R + 4 by ring] at this
  have hBoxFixedProjNormLe : norm2 (fixedProj (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.fixed_proj_properties y₁ f₁ 0 1).2.1]
    linarith [SplitSupportEstimates.norm_box_le_add h (fixedProj y₁) (fixedProj f₁)]
  have hAssignmentBox := hAssignmentConclusion (y₁ ⊞₂ f₁) fx hBoxDeltaBound hxI hBoxFixedProjNormLe
  have hBoxAssoc : (cellAssignment ⊞₂ y₁) ⊞₂ f₁ = cellAssignment ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : SupportedOn weights (0 : h.W.M.F) := fun g _ _ _ => action_zero g
    have := (h.toExt.box_interchange_and_gram_of_disjoint weights (I ∪ yIndexSet ∪ fIndexSet) hNonempty cellAssignment 0 y₁ f₁ hInvariant h0 hYOneSupportedUnion hFOneSupportedUnion).1
    simpa only [zero_box, box_zero] using this
  have hchain := chain_of_normal h hL ν hdisj hsupp
    (m := supportedSet + supportedSet * (2 * supportedSet * R + 4) * Real.log (2 * (2 * supportedSet * R + 4) / δ) ^ 2)
    (R₁ := 4 * supportedSet * R + 10) hδ (by linarith) hAssignment hYOneSpec hFOneSpec (h.toExt.is_finite_basic_box hAssignment hYOneSpec)
    (SplitSupportEstimates.mono49 hAssignmentAux (by linarith)) (SplitSupportEstimates.mono49 my (by linarith))
    (SplitSupportEstimates.mono49 hFOneCondition (by linarith))
    (SplitSupportEstimates.mono49 (GridBounded.box hδ hAssignmentAux my) (by linarith)) (by rw [hBoxAssoc]; linarith)
  have hGFixesYHat : g • ŷ = ŷ := hYHatFixed g hMemW
  have hGPrimeFixesS : g' • S = S := hSFixed g' hDepAux
  have hGFixesRhoFPrime : g • (ρ • F') = ρ • F' := by rw [smul_comm, hFFixed2 g hMemW]
  have hFixedProjYNormLeE : norm2 (fixedProj y) ≤ E := (SplitSupportEstimates.norm_projection_le_dist_of_in_fixed_polar h hYHatPolar).trans hDistLe25
  have hFixedProjSmulYNormLeE : norm2 (fixedProj (g • y)) ≤ E := by rw [(fixed_proj_invariant_and_fixed g y).1]; exact hFixedProjYNormLeE
  have hSmulF : InFixedPolar (ρ • F') := hFPolar2.smul ρ
  have hFixedProjNormLe : norm2 (fixedProj f) ≤ κ := (SplitSupportEstimates.norm_projection_le_dist_of_in_fixed_polar h hSmulF).trans hFSpec
  have hSmulFixedProjNormLe : norm2 (fixedProj (g • f)) ≤ κ := by rw [(fixed_proj_invariant_and_fixed g f).1]; exact hFixedProjNormLe
  have hDistToS : dist cellAssignment S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [hGPrimeFixesS]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle cellAssignment S₀ S, dist_triangle S₀ (g' • S₁) S]
  have hDistYToYHat : dist y₁ ŷ ≤ (supportedSet + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [hGFixesYHat]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left hFixedProjSmulYNormLeE hc0]
  have hDistFToSmul : dist f₁ (ρ • F') ≤ (supportedSet + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [hGFixesRhoFPrime]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left hSmulFixedProjNormLe hc0]
  have hDistPairLe : dist (cellAssignment ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((supportedSet + 1) * E + 3 * δ) := by
    rw [box_comm ŷ S]; linarith [dist_box_eq_of_compatible cellAssignment y₁ S ŷ]
  have hDistTripleLe : dist ((cellAssignment ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((supportedSet + 1) * E + 3 * δ)) + ((supportedSet + 1) * κ + 3 * δ) := by
    linarith [dist_box_eq_of_compatible (cellAssignment ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have hTotalNonneg : 0 ≤ h.supportWeight ν := supportWeight_nonneg h ν
  have hT : h.supportWeight ν = (∑ p ∈ P₁, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) +
      ∑ p ∈ P₂, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o := by
    rw [LocalExpansionData.supportWeight, hsupp, Finset.sum_union hdisj]
  have hFirstSumNonneg : 0 ≤ ∑ p ∈ P₁, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (SplitSupportEstimates.prime_weight_nonneg h p) dist_nonneg
  have hSecondSumNonneg : 0 ≤ ∑ p ∈ P₂, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (SplitSupportEstimates.prime_weight_nonneg h p) dist_nonneg
  have hAdjustedDSmul : h.adjustedD ν (g • y) = h.adjustedD ν y :=
    adjusted_d_smul_of_fixed h ν t hn g (fun p hp => (ht p hp).2.2 g hMemW) hy.fin
  have hAdjustedDYLe : h.adjustedD ν y₁ ≤ U + supportedSet * R * Real.log (2 * R / δ) + (supportedSet * E + 3 * δ) * h.supportWeight ν := by
    have h1 := hYOneConclusion ν
    have h2 : (supportedSet * norm2 (fixedProj (g • y)) + 3 * δ) * h.supportWeight ν ≤ (supportedSet * E + 3 * δ) * h.supportWeight ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hFixedProjSmulYNormLeE hc0]) hTotalNonneg
    linarith
  have hWeightedSupportNonneg : 0 ≤ weightedSum8 ν S := by
    unfold weightedSum8
    refine Finset.sum_nonneg fun p hp => mul_nonneg (SplitSupportEstimates.prime_weight_nonneg h p) ?_
    rw [hn p hp]
    exact stagePairing_nonneg_of_indep h hW hDataZ hIndep41 hSPolar hSFixed (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have hWeightedSupportLower : weightedSum8 ν S - (2 * κ + 2 * δ) * h.supportWeight ν ≤ weightedSum8 ν cellAssignment := by
    have h1 := abs_sub_weighted_support_sum_le h ν cellAssignment S
    have h2 := neg_abs_le (weightedSum8 ν cellAssignment - weightedSum8 ν S)
    have h3 : dist cellAssignment S * h.supportWeight ν ≤ (2 * κ + 2 * δ) * h.supportWeight ν :=
      mul_le_mul_of_nonneg_right hDistToS hTotalNonneg
    linarith
  have hP1 := SplitSupportEstimates.weighted_sum_le_add_dist_bound h ν P₁ (cellAssignment ⊞₂ y₁) (ŷ ⊞₂ S) hDistPairLe
  have hP2 := SplitSupportEstimates.weighted_sum_le_add_dist_bound h ν P₂ ((cellAssignment ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') hDistTripleLe
  have hSecondSumDistBound := SplitSupportEstimates.weighted_sum_le_add_dist_bound h ν P₂ (ρ • F') f₁ (D := (supportedSet + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact hDistFToSmul)
  have hPairFirstMomentZero : (ŷ ⊞₂ S).mean2 = 0 := by rw [Filtration2.degree_box, hYHatMomentZero, hS0, add_zero]
  have hNuOnSecond : ∀ p ∈ P₂, ν.n p = (h.stageFactor p).nu2 (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have hSecondWeightedBLe : ∑ p ∈ P₂, h.logPrimeWeight p * (h.stageFactor p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.logPrimeWeight p * (a * (ρ * norm2 F' ^ 2 + pairing2 (ŷ ⊞₂ S) F' + norm2 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (SplitSupportEstimates.prime_weight_nonneg h p)
    rw [hNuOnSecond p hp]
    exact pairing_add_smul_le (h.stageFactor p) hPairFirstMomentZero hFirstMomentZero13 hρ a
  have hSecondWeightedNormLe : ∑ p ∈ P₂, h.logPrimeWeight p * (a * ρ * norm2 F' ^ 2) ≤
      ∑ p ∈ P₂, h.logPrimeWeight p * (h.stageFactor p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (SplitSupportEstimates.prime_weight_nonneg h p)
    rw [hNuOnSecond p hp]
    exact norm_sq_le_pairing_smul (h.stageFactor p) hFirstMomentZero13 ρ a
  have hsub : ∑ p ∈ P₂, h.logPrimeWeight p * (a * (ρ * norm2 F' ^ 2 + pairing2 (ŷ ⊞₂ S) F' + norm2 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.logPrimeWeight p * (a * ρ * norm2 F' ^ 2) =
      ∑ p ∈ P₂, h.logPrimeWeight p * (a * (pairing2 (ŷ ⊞₂ S) F' + norm2 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hRadiusBound := log_square_terms_le_mul hc hR hB hB₁ hκ hKappaLeOne
  rw [← hDeltaEq] at hRadiusBound
  have hErrorCoeffLe := linear_error_terms_le hc hE hκ hδ.le hThirtyDeltaLeKappa
  have hScaledErrorLe := mul_le_mul_of_nonneg_right hErrorCoeffLe hTotalNonneg
  have hFirstErrorNonneg : 0 ≤ ((supportedSet + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o :=
    mul_nonneg (by positivity) hFirstSumNonneg
  rw [hT] at hScaledErrorLe hWeightedSupportLower hAdjustedDYLe ⊢
  linarith

end ZeroEstimates.Field.Quantitative2.admissibleDefect
