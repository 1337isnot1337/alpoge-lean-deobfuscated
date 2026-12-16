/- Reading edition
A near isometry comparison lemma, a numeric three term inverse power estimate, and their
assembly into an exchange step for Galois indexed transport quantities.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.G.GaloisTwistedPrimePoints
public import P.Zeta.S.StageChainGramRenamingSymmetry
public import P.Zeta.S.StageChainTransvectionApproximation
public import P.Zeta.P.PairedStageChainSquaredNormBounds
public import P.Zeta.S.SwappedStageProfileGramBound
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_le_of_near_isometry {R : Type*} [MetricSpace R] [MetricCone R] [CompleteCATZeroSpace R] (a b c yb ub wb : R) (θ radius13 e : ℝ)
    (hip : pairing2 a b = pairing2 yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : pairing2 yb c ≤ pairing2 yb wb + θ)
    (hnb : norm2 b ≤ radius13) (hny : norm2 yb ≤ radius13) (he : θ + radius13 * θ + radius13 * θ ≤ e) : pairing2 yb ub ≤ pairing2 yb wb + e := by
  have f1 := MetricCone.abs_inner_sub_le_norm_mul_dist b a yb
  have f2 := MetricCone.abs_inner_sub_le_norm_mul_dist yb b c
  rw [MetricCone.inner_comm a b] at hip
  rw [MetricCone.inner_comm b yb] at f1
  have g1 : norm2 b * dist a yb ≤ radius13 * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (MetricCone.normOf_nonneg b) hnb)
  have g2 : norm2 yb * dist b c ≤ radius13 * θ := mul_le_mul hny hdu dist_nonneg (le_trans (MetricCone.normOf_nonneg yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem three_term_inv_pow_le {Z : ℝ} (hDataZ : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hFourLeZSq : 4 ≤ Z ^ 2 := by nlinarith
  have hZPowSplit : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos hZPos k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [hZPowSplit]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hFourLeZSq (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem shift_le_update_shift_add_err (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.gramPairing F F' t q X ≤
        E.gramPairing F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cC, hC⟩ := exists_separating_element5 (L := L)
  obtain ⟨cM, hM⟩ := StageChainComparisons.exists_uniform_gram_eq hH κ
  obtain ⟨cN, hN⟩ := StageChainComparisons.dist_combinedOutput_shiftByIntegralVector_le hH κ (k + κ + 6)
  obtain ⟨cB, hB⟩ := StageChainComparisons.paired_weight_level_set_norm_sq_bounds hH κ
  obtain ⟨cS, hS⟩ := StageChainComparisons.gram_box_gather_le_gram_add_inv_pow hH κ (k + κ + 6)
  refine ⟨cC + cM + cN + cB + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hT hxy htx hTy hle hQ hS1
    hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hStepCondition hKernelEq
  have hWithin : ∀ c' : ℕ, c' ≤ cC + cM + cN + cB + cS → E.withinBounds c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  obtain ⟨v, hVSpec, hv1, hVFinal⟩ := hC E (hWithin cC (by omega)) τ τ' hKernelEq
  obtain ⟨-, hMEstimate⟩ := hM E (hWithin cM (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF'
    hT hxy htx hTy hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hStepCondition hKernelEq
  obtain ⟨hdy, hdu⟩ := hN E (hWithin cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF'
    hT hxy htx hTy hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hStepCondition hKernelEq v hVSpec hv1 hVFinal
  obtain ⟨hny, hBSquareBound⟩ := hB E (hWithin cB (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF'
    hT hxy htx hTy hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hStepCondition hKernelEq
  have hst := hS E (hWithin cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF'
    hT hxy htx hTy hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hStepCondition hKernelEq
  obtain ⟨-, hn2, hip⟩ := hMEstimate v
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny hBSquareBound
  have hNyBound := (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) hZPowNonneg two_ne_zero).1 hny
  have hBRootBound := (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) hZPowNonneg two_ne_zero).1 hBSquareBound
  have h1 : (fun z => E.weightLevelSet (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.weightLevelSet (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [hTy]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.weightLevelSet (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y := by
    funext z
    simp only [swapProfiles]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, hTy]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.gramPairing F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X))
        (E.S.reduce2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X)) := by
    unfold gramPairing
    rw [h1, h2]
  rw [hR]
  exact gram_le_of_near_isometry _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le hBRootBound) hNyBound (three_term_inv_pow_le hZ2 k κ)

end ZetaTheory.ZeroDensityData2

end
