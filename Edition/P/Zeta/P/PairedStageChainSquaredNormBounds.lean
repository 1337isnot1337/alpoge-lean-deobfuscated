/- Reading edition
Combines stage-chain and family size hypotheses to bound both transferred box sums in
squared norm by Z raised to 2κ + 8.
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

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainComparisons
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem paired_weight_level_set_norm_sq_bounds (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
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
    norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨cN, hN⟩ := NormWeightBounds.norm_sq_family_gather_le (L := L) κ
  refine ⟨cN, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hSpec hxy htx hLeAux hle hQ
    hS0 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hFamilyCondition4 hj₁ hj₂ hFi hStepCondition hKernelEq
  have hFLevel : ∀ n ≤ r₁, ∀ z, E.SizeParams m (E.weightLevelSet (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E (hF.2.2 n hn), hLevelAux7 z⟩
  have hFPrimeLevel : ∀ n ≤ r₂, ∀ z, E.SizeParams m (E.weightLevelSet (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E (hF'.2.2 n hn), hLevelAux7 z⟩
  exact ⟨hN E hE m (fun z => E.weightLevelSet (F (t z).1)) q X hcard (fun z => hFLevel _ (hle z).1 z) hFamilyCondition4,
    hN E hE m (fun z => E.weightLevelSet (F' (t z).2)) q X hcard (fun z => hFPrimeLevel _ (hle z).2 z) hFamilyCondition4⟩

end ZetaTheory.ZeroDensityData2.StageChainComparisons

end
