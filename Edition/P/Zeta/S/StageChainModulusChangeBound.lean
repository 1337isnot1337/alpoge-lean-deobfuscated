/- Reading edition
Proves Gram symmetry, stage-chain extraction, and a power inequality to show that
replacing compatible moduli in a stage-chain Gram pairing increases the value by at most
an inverse power of Z.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.F.FamilyModulusChangeCouplingPart2
public import P.Zeta.C.ChainEndpointProfileStability
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem gram_comm4 {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : pairing2 x y = pairing2 y x := by
  simp only [pairing2, dist_comm]
  ring

private theorem stage_at_le (E : ZeroDensityData2 L) {m n s : ℕ} {G : ℕ → DepthProfile L} (hG : E.IsBoundedIncrementSequence m n G)
    (hs : s ≤ n) : E.ImportedChain m s (G s) := by
  obtain ⟨h0, hStep, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => hStep i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem two_mul_Z_pow_mul_inv_le {Z : ℝ} (hDataZ : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have hZPos : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZPos]
    exact hDataZ
  nlinarith

theorem liftWithHigh (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → ProductCompatibility E m r₁ r₂ F F' → AdmissibleStageParameters E m r₁ r₂ t q → AdmissibleStageParameters E m r₁ r₂ t q' →
      E.jointlyNondegenerate X →
      ∃ X' : ∀ z, SampleDomain → ResidueVector E.w.D (q' z), E.jointlyNondegenerate X' ∧ E.gramPairing F F' t q X ≤ E.gramPairing F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hKBoundSpec⟩ := ZeroDensityData2.dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + κ + 2)
  obtain ⟨c₂, hHBoundSpec⟩ := ZeroDensityData2.level_stability_of_chain_endpoint (L := L) hH k'
  obtain ⟨c₃, hN⟩ := ZeroDensityData2.norm_sum_gather_le (L := L) κ
  obtain ⟨c₄, hFinalBoundSpec⟩ := FamilyModulusChange.exists_family_modulus_coupling (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBoundsThird : E.withinBounds c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWithinFinalBound : E.withinBounds c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, hMCondition, hmn, hRankLe, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, hProduct⟩ := hP
  obtain ⟨-, hq', hProductPrime⟩ := hP'
  obtain ⟨X', hX', hXRelation⟩ := hFinalBoundSpec E hWithinFinalBound m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have hSchemeRestriction : ∀ {n s : ℕ} {G : ℕ → DepthProfile L}, E.IsBoundedIncrementSequence m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.liftStable m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.weightLevelSet (G s)) := by
    intro n s G hG hs hn
    have hSLeZCube : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) hRankLe
    exact ZeroDensityData2.liftStable.mono le_rfl (hs.trans hn) le_rfl
      (hHBoundSpec E hBoundsSecond m s (G s) hm1 hMCondition hmn hSLeZCube (stage_at_le E hG hs))
  have hSchemeParamProperty : ∀ {n s p : ℕ} {G : ℕ → DepthProfile L}, E.IsBoundedIncrementSequence m n G → s ≤ n → IsAdmissibleExtension E.w E.sc m p →
      E.SizeParams m (E.weightLevelSet (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, hMCondition, BandProfile.boundedProfile_on_of_admissible E (stage_at_le E hG hs), hA⟩
  have hFSqrtBound := hKBoundSpec E hBoundsFirst m (r₁ + r₂) (fun z => E.weightLevelSet (F (t z).1)) q q' X X' hι
    (fun z => hSchemeParamProperty hF (ht z).1 (hProduct z)) (fun z => hSchemeParamProperty hF (ht z).1 (hProductPrime z))
    (fun z => hSchemeRestriction hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' hXRelation
  have hFPrimeSqrtBound := hKBoundSpec E hBoundsFirst m (r₁ + r₂) (fun z => E.weightLevelSet (F' (t z).2)) q q' X X' hι
    (fun z => hSchemeParamProperty hF' (ht z).2 (hProduct z)) (fun z => hSchemeParamProperty hF' (ht z).2 (hProductPrime z))
    (fun z => hSchemeRestriction hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' hXRelation
  have hXNondeg : ∀ z, Uniform2 (X z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).1 hX).1 z
  have hXPrimeNondeg : ∀ z, Uniform2 (X' z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X')).1 hX').1 z
  have hnA : norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S)]
    exact hN E hBoundsThird m (fun z => E.weightLevelSet (F (t z).1)) q X hι (fun z => hSchemeParamProperty hF (ht z).1 (hProduct z)) hXNondeg
  have hnB : norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S)]
    exact hN E hBoundsThird m (fun z => E.weightLevelSet (F' (t z).2)) q' X' hι (fun z => hSchemeParamProperty hF' (ht z).2 (hProductPrime z)) hXPrimeNondeg
  have h1 := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X'))
  have h2 := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X')) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q' X'))
  rw [gram_comm4 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X')) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)), gram_comm4 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X')) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q' X'))] at h2
  have hZPos : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
    positivity
  have e1 : norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) * dist (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA hFPrimeSqrtBound dist_nonneg (le_trans (normOf_nonneg _) hnA)
  have e2 : norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q' X')) * dist (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB hFSqrtBound dist_nonneg (le_trans (normOf_nonneg _) hnB)
  have hKappaKBound := two_mul_Z_pow_mul_inv_le (le_trans (by norm_num) E.hundred_le) κ k
  unfold ZeroDensityData2.gramPairing
  have hFirstUpper := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end ZetaTheory.ZeroDensityData2.StageChainGram

end
