/- Reading edition
Controls disagreement under matrix action and compares transformed Gram pairings after
replacing one profile family by a common profile and changing the other input family.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.F.FixedPolarBoxSumOrthogonality
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.S.ScaleParameterNumericBounds
public import P.Zeta.M.ModulusReductionAndBalancedLifts
public import P.Zeta.M.MatrixLiftReductionAndNondegeneracy
public import P.Zeta.C.CommonProfileBoxSumGramTransfer
public import P.Zeta.S.ShiftSubtractionNegligible
public import P.Zeta.L.LiftedGramComparison
public import P.Zeta.G.GatheredSumSplittingAndMatrixComparison
public import P.Zeta.T.TransferAcrossModuli

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ApproximateMatrixComparison

private theorem gram_comm2 {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : pairing2 x y = pairing2 y x := by
  simp only [pairing2, dist_comm]
  ring

private theorem disagreement_comm {α : Type*} (A B : SampleDomain → α) :
    prob (fun ω => A ω ≠ B ω) = prob (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem disagreement_triangle2 {α : Type*} (A B C : SampleDomain → α) :
    prob (fun ω => A ω ≠ C ω) ≤ prob (fun ω => A ω ≠ B ω) + prob (fun ω => B ω ≠ C ω) := by
  unfold prob
  calc pairConsistencyIndicator.real {ω | A ω ≠ C ω} ≤ pairConsistencyIndicator.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem matrix_disagreement_le_sum (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (X' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)) (i : ι) :
    prob (fun ω => E.matrixCombine G r X i ω ≠ E.matrixCombine G r X' i ω) ≤
      ∑ l, prob (fun ω => E.upper_companion r (X l) ω ≠ E.upper_companion r (X' l) ω) := by
  unfold prob
  calc pairConsistencyIndicator.real {ω | E.matrixCombine G r X i ω ≠ E.matrixCombine G r X' i ω} ≤
        pairConsistencyIndicator.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.upper_companion r (X l) ω ≠ E.upper_companion r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [ZeroDensityData2.matrixCombine]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem gram_le_of_approx_matrix_change : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)) (W' : ∀ i, SampleDomain → ResidueVector E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m s (q i)) → (∀ i, E.SizeParams m (c i) (q' i)) →
      (∀ i, E.SizeParams m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (a i)) → E.liftStable m r (E.Z ^ k')⁻¹ s → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → (∀ i, E.AdmissibleModulus m r (q'' i)) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate W → E.jointlyNondegenerate W' →
      (∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, prob (fun ω => E.upper_companion r (W' i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := Moduli.level_moduli_bounds (L := L)
  obtain ⟨cF, hF⟩ := Moduli.sizeParams_of_admissible_le_top (L := L)
  obtain ⟨cBase, hBase⟩ := Moduli.exists_disjoint_uniform_copy (L := L) κ
  obtain ⟨degA, cA, hA⟩ := Moduli.gram_le_of_adjoin_common_profile (L := L) κ (k + 4)
  obtain ⟨auxLevel, hAuxStep⟩ := Moduli.dist_sum_sub_shift_le (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cK, hK⟩ := Moduli.gram_le_gram_lift_add_err (L := L) κ (k + 4)
  obtain ⟨stableLevel, hSt⟩ := Moduli.lifted_matrix_gram_comparison (L := L) κ (k + 4)
  obtain ⟨degT, cT, hT⟩ := Moduli.transfer (L := L) κ (k + 4)
  obtain ⟨degOne, c1, hR1⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + 4 + κ + 1)
  obtain ⟨degTwo, c2, hRTwo⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + 5 + κ + 1)
  obtain ⟨degThree, cThree, hRThree⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨degA + degT + degOne + degTwo + degThree, cS + cF + cBase + cA + auxLevel + cK + stableLevel + cT + c1 + c2 + cThree + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr hqBound hDetNe hFa hFs hFc hFcPrime hle hBallMem hRs hWeighted
    hSpecs hSizeBound20 hSizePrime hX hW hW' hReduced2 hReducedAux
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hτ : 0 < E.sc.τ := E.sc.tauPos
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.combinedOutput a q X = E.combinedOutput (fun _ => s) q X := by
      unfold ZeroDensityData2.combinedOutput
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.combinedOutput c q' W = E.combinedOutput c q'' W' := by
      unfold ZeroDensityData2.combinedOutput
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have hES : E.withinBounds cS := hE.mono (by omega)
  have hEF : E.withinBounds cF := hE.mono (by omega)
  have hWithinBase : E.withinBounds cBase := hE.mono (by omega)
  have hEA : E.withinBounds cA := hE.mono (by omega)
  have hWithinAux2 : E.withinBounds auxLevel := hE.mono (by omega)
  have hEK : E.withinBounds cK := hE.mono (by omega)
  have hWithinStable : E.withinBounds stableLevel := hE.mono (by omega)
  have hET : E.withinBounds cT := hE.mono (by omega)
  have hWithinBoundsCOne : E.withinBounds c1 := hE.mono (by omega)
  have hWithinSecondBound : E.withinBounds c2 := hE.mono (by omega)
  have hEThree : E.withinBounds cThree := hE.mono (by omega)
  have hEN : E.withinBounds cN := hE.mono (by omega)
  have hStepBound : ∀ {b : GaloisWeightFamily L} (j : ℕ), j ≤ degA + degT + degOne + degTwo + degThree →
      E.liftStable m r (E.Z ^ (degA + degT + degOne + degTwo + degThree))⁻¹ b → E.liftStable m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    liftStable.mono le_rfl le_rfl (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ hj)) h
  have hZPowCancel : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), one_mul]
  have hmLeZ : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, hSBound, hST, hDistLe, hCubeLe, -, h32, hTwoDivT, hTwoLe, hSAux, hrUpper⟩ := hS E hES m r hmLeZ hr
  obtain ⟨normalizedShiftedX, D, H, hCAgreement, hCAux12, hD, hDAux14, hDProp, hTripleNondeg, hIndependence⟩ :=
    hBase E hWithinBase r q q' X W hcard hr (fun i => (hSpecs i).2.1) hX hW
  have hSizeA : ∀ i, E.SizeParams m (a i) (Moduli.levelModulus E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 hTwoLe
  have hSizeS : ∀ i, E.SizeParams m s (Moduli.levelModulus E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) hSBound hSAux
  have hFcTop : ∀ i, E.SizeParams m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨hTripleFirst, hTripleSecond, -, -⟩ := Moduli.matrix_lift_nondegeneracy_properties E G r normalizedShiftedX D H hrUpper (fun _ => hCubeLe) hDetNe hTripleNondeg
  have hCNormLeZPow : norm2 (E.S.reduce2 (E.combinedOutput c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S)]
    exact hN E hEN m c q' W hcard hFc (FixedPolarOrthogonality.nondegenerate_of_pi hW)
  have hNormXLeZPow : norm2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S)]
    exact hN E hEN m (fun _ => s) q X hcard hFs (FixedPolarOrthogonality.nondegenerate_of_pi hX)
  have hnα : norm2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂
      E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S)]
    refine (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.normFromZero_boxAdd_le (h := E.w.toLocalExpansionData) _ _).trans ?_
    have h1 := hN E hEN m a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) hcard hSizeA hTripleFirst
    have h2 := hN E hEN m (fun _ => s) (fun _ => Moduli.levelModulus E 3) D hcard hSizeS (FixedPolarOrthogonality.nondegenerate_of_pi hD)
    linarith
  have hCompanionXError : ∀ i, prob (fun ω => E.upper_companion r (X i) ω ≠ E.upper_companion r (normalizedShiftedX i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [disagreement_comm]
    exact hCAux12 i
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hOneLeZ
  have hsum : ∀ i, prob (fun ω => E.matrixCombine G r X i ω ≠ E.matrixCombine G r normalizedShiftedX i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (matrix_disagreement_le_sum E G r X normalizedShiftedX i).trans ?_
    calc ∑ l, prob (fun ω => E.upper_companion r (X l) ω ≠ E.upper_companion r (normalizedShiftedX l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => hCompanionXError l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have hTauFractionLe : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E hWithinBoundsCOne m r a q (fun _ => Moduli.levelModulus E 2) X normalizedShiftedX hcard hFa hSizeA (fun i => hStepBound degOne (by omega) (hBallMem i))
    hSpecs (fun _ => hS2) hX hCAgreement (fun i => (hCompanionXError i).trans hTauFractionLe)
  have hGramXWLe : pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤
      pairing2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) normalizedShiftedX)) (E.S.reduce2 (E.combinedOutput c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput a q X))
      (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) normalizedShiftedX))
    rw [gram_comm2 (E.S.reduce2 (E.combinedOutput c q' W)), gram_comm2 (E.S.reduce2 (E.combinedOutput c q' W))] at h
    have hb : norm2 (E.S.reduce2 (E.combinedOutput c q' W)) * dist (E.S.reduce2 (E.combinedOutput a q X))
        (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) normalizedShiftedX)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← hZPowCancel (k + 4)]
      exact mul_le_mul hCNormLeZPow d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have hAResult := hA E hEA m r a c s (fun _ => Moduli.levelModulus E 2) q' (fun _ => Moduli.levelModulus E 3) normalizedShiftedX W D hcard hr hSizeA
    hFc hSizeS (hStepBound degA (by omega) hRs) (fun i => hStepBound degA (by omega) (hWeighted i)) (fun _ => hSBound) hSizeBound20 hCAgreement hW hD hDAux14 hIndependence
  have d2 := hAuxStep E hWithinAux2 m a s (fun _ => Moduli.levelModulus E 2) (fun _ => Moduli.levelModulus E 3) normalizedShiftedX D hcard hSizeA hSizeS hle
    (fun _ => h32) hDAux14
  have hGramShiftedSum : pairing2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) normalizedShiftedX ⊞₂
        E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤
      pairing2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂
        E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) (E.S.reduce2 (E.combinedOutput c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput c q' W))
      (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) normalizedShiftedX ⊞₂ E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D))
      (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂
        E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D))
    rw [gram_comm2 (E.S.reduce2 (E.combinedOutput c q' W)), gram_comm2 (E.S.reduce2 (E.combinedOutput c q' W))] at h
    have hb : norm2 (E.S.reduce2 (E.combinedOutput c q' W)) * dist
        (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) normalizedShiftedX ⊞₂ E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D))
        (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂
          E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← hZPowCancel (k + 4), dist_comm]
      exact mul_le_mul hCNormLeZPow d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have hCompanionWError : ∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.upper_companion r ((Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H) (fun l => Moduli.subCastVal (normalizedShiftedX l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [Moduli.matrix_lift_reduction_of_dvd E G r normalizedShiftedX D H hrUpper (fun _ => hDistLe) (fun _ => hCubeLe) i]
    have h := disagreement_triangle2 (E.upper_companion r (W i)) (E.matrixCombine G r X i) (E.matrixCombine G r normalizedShiftedX i)
    linarith [hReduced2 i, hsum i]
  have d3 := hRTwo E hWithinSecondBound m r c q' (fun _ => E.top) W (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H) (fun l => Moduli.subCastVal (normalizedShiftedX l) (D l))) hcard hFc hFcTop (fun i => hStepBound degTwo (by omega) (hWeighted i))
    hSizeBound20 (fun _ => hST) hW hTripleSecond hCompanionWError
  have hGramCombinedSum : pairing2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤ pairing2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H) (fun l => Moduli.subCastVal (normalizedShiftedX l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H) (fun l => Moduli.subCastVal (normalizedShiftedX l) (D l)))))
    have hb : norm2 (E.S.reduce2 (E.combinedOutput a (fun _ => Moduli.levelModulus E 2) (fun i => Moduli.subCastVal (normalizedShiftedX i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) (fun _ => Moduli.levelModulus E 3) D)) * dist (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H) (fun l => Moduli.subCastVal (normalizedShiftedX l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := hZPowCancel (k + 5)
      have hTwoInvZPowLe : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hZPos]
          linarith [E.hundred_le]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := hTwoInvZPowLe
    linarith [(abs_le.mp h).2]
  have hKResult := hK E hEK m r a c s G (fun _ => Moduli.levelModulus E 2) (fun _ => Moduli.levelModulus E 3) normalizedShiftedX D H hcard hr hqBound
    hDetNe hSizeA hSizeS hFcTop (fun _ => hDistLe) (fun _ => hCubeLe) (fun _ => h32) (fun _ => hTwoDivT) hTripleNondeg
  have hStResult := hSt E hWithinStable m r a c s G (fun _ => Moduli.levelModulus E 2) (fun _ => Moduli.levelModulus E 3) normalizedShiftedX D H hcard hr hqBound
    hDetNe hSizeA hSizeS hFcTop (fun _ => hDistLe) (fun _ => hCubeLe) (fun _ => h32) (fun _ => hTwoDivT) hTripleNondeg
  have hTResult := hT E hET m r c s G q q' (fun _ => Moduli.levelModulus E 3) X W D H hcard hr hqBound hDetNe hFs hSizeS hFc hFcTop
    (hStepBound degT (by omega) hRs) (fun i => hStepBound degT (by omega) (hWeighted i)) hSpecs hSizeBound20 (fun _ => hSBound) (fun _ => hCubeLe) hX hW hDProp hReduced2
  have hCompanionWPrimeError : ∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.upper_companion r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := disagreement_triangle2 (E.upper_companion r (W i)) (E.matrixCombine G r X i) (E.upper_companion r (W' i))
    rw [disagreement_comm (E.matrixCombine G r X i)] at h
    linarith [hReduced2 i, hReducedAux i]
  have hRThreeResult := hRThree E hEThree m r c q' q'' W W' hcard hFc hFcPrime (fun i => hStepBound degThree (by omega) (hWeighted i)) hSizeBound20 hSizePrime hW hW'
    hCompanionWPrimeError
  have hGramSXWLe : pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤ pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput c q'' W'))
    have hb : norm2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) * dist (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← hZPowCancel (k + 4)]
      exact mul_le_mul hNormXLeZPow hRThreeResult dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have hEightInvZPowLe : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hInvZPowPos : 0 < (E.Z ^ k)⁻¹ := by positivity
    have hEightLeZFourth : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.hundred_le (by simpa using pow_le_pow_right₀ hOneLeZ (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hEightLeZFourth
    rw [pow_add, mul_inv]
    nlinarith
  linarith [hGramXWLe, hAResult, hGramShiftedSum, hGramCombinedSum, hKResult, hStResult, hTResult, hGramSXWLe]

end ApproximateMatrixComparison

end ZetaTheory.ZeroDensityData2

end
