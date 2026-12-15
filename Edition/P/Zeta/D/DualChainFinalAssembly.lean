/- Reading edition
Establishes the dual-chain assembly estimate under band approximants, yielding polynomial
scale bounds on the level-set profile weights at adjacent stages of two disjoint-orbit
stage chains.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.G.GatherNormAndProfileWeightBounds
public import P.Zeta.S.StageChainSquaredNormVariation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DualChainSymmetry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_bound_weight_level_set_sizes (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |norm2 (E.S.reduce2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X)) ^ 2 - norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm2 (E.S.reduce2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm2 (E.S.stepFiber (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ norm2 (E.S.stepFiber (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      totalWeightSum m (E.weightLevelSet (F (i + 1))) + ∑ z : OtherIndices x y, totalWeightSum m (E.weightLevelSet (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      totalWeightSum m (E.weightLevelSet (F' (j + 1))) + ∑ z : OtherIndices x y, totalWeightSum m (E.weightLevelSet (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      totalWeightSum m (E.weightLevelSet (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ totalWeightSum m (E.weightLevelSet (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      totalWeightSum m (E.weightLevelSet (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ totalWeightSum m (E.weightLevelSet (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := NormWeightBounds.norm_sq_family_gather_le (L := L) κ
  obtain ⟨cS, hS⟩ := StageChainNormVariation.sq_norm_change_two_profiles_le hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hSpec hxy htx hLeAux hle hQ
    hS0 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hNondeg8 hj₁ hj₂ hFi hIndex8 hKernelEq
  have hWithinN : E.withinBounds cN := hE.mono (le_max_left _ _)
  have hWithinS : E.withinBounds cS := hE.mono (le_max_right _ _)
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZFourLe : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hOneLeZ (by omega)
  have hZEightLe : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hOneLeZ (by omega)
  have hFLevel : ∀ n ≤ r₁, ∀ z, E.SizeParams m (E.weightLevelSet (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E (hF.2.2 n hn), hLevelAux7 z⟩
  have hFPrimeLevel : ∀ n ≤ r₂, ∀ z, E.SizeParams m (E.weightLevelSet (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E (hF'.2.2 n hn), hLevelAux7 z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [hLeAux] at hy
  have hNF := hN E hWithinN m (fun z => E.weightLevelSet (F (t z).1)) q X hcard (fun z => hFLevel _ (hle z).1 z) hNondeg8
  have hNApplied := hN E hWithinN m (fun z => E.weightLevelSet (F' (t z).2)) q X hcard (fun z => hFPrimeLevel _ (hle z).2 z) hNondeg8
  have hNormPairEst := hN E hWithinN m (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [swapProfiles]
    split_ifs
    · exact hFPrimeLevel _ (hle y).2 z
    · exact hFPrimeLevel _ (hle x).2 z
    · exact hFPrimeLevel _ (hle z).2 z) hNondeg8
  have hLeTop : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have hNormXSqLe2 : norm2 (E.S.stepFiber (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (NormWeightBounds.norm_sq_uniformization_le E (X x) (NormWeightBounds.nondegenerate_component5 E hNondeg8 x) ?_) hZEightLe
    rw [hCoordCondition5]
    exact hLeTop _ hS2.2.2
  have hNormYSqLe : norm2 (E.S.stepFiber (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (NormWeightBounds.norm_sq_uniformization_le E (X y) (NormWeightBounds.nondegenerate_component5 E hNondeg8 y) ?_) hZEightLe
    rw [hqz y (Ne.symm hxy)]
    exact hLeTop _ hS0.2.2
  have hM : ∀ n ≤ r₁, totalWeightSum m (E.weightLevelSet (F n)) ≤ E.Z ^ 4 := fun n hn =>
    NormWeightBounds.profile_weight_levelSet_le E (hF.2.2 n hn) hMoment
  have hM' : ∀ n ≤ r₂, totalWeightSum m (E.weightLevelSet (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    NormWeightBounds.profile_weight_levelSet_le E (hF'.2.2 n hn) hMoment
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : OtherIndices x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (OtherIndices x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hOneLeZ
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : OtherIndices x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : OtherIndices x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (OtherIndices x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hOneLeZ (by omega)
  refine ⟨hS E hWithinS m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hSpec hxy htx hLeAux hle hQ
      hS0 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hNondeg8 hj₁ hj₂ hFi hIndex8 hKernelEq, hNF, hNApplied, hNormPairEst, hNormXSqLe2, hNormYSqLe,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans hZFourLe, (hM _ hy.1).trans hZFourLe, (hM' _ hx.2).trans hZFourLe, (hM' _ hy.2).trans hZFourLe⟩

end ZetaTheory.ZeroDensityData2.DualChainSymmetry

end
