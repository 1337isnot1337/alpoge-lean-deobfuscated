/- Reading edition
Establishes stabilizer invariance and a Gram upper bound for jointly nondegenerate
families, then controls the effect of adjoining a common profile box sum.
-/

module
public import P.Zeta.G.GatheredSumGramLowerBounds
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.StabilizerFixedGramDecay
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.I.IndependentCoordinateMixingBound
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GatheredGramBounds

theorem mapped_sum_fixed_by_stabilizer (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (hFa : ∀ i, E.SizeParams m (a i) (q i))
    (hX : E.jointlyNondegenerate X) : Invariant2 (fun ω i => X i ω) (E.S.reduce2 (E.combinedOutput a q X)) := by
  have hfix : Invariant2 (fun ω i => X i ω) (E.combinedOutput a q X) := by
    show Invariant2 _ (coneSum Finset.univ fun i => E.ℛ.evalOrZero (a i) (q i) (X i))
    refine ZeroEstimates.Field.Quantitative2.IndependentFamily4.fixedBy_finsetBoxSum E.w Finset.univ (ImportedChain.fixedByStabilizer_zero _) fun i _ => ?_
    have hChainA : ShiftChainCondition E.w E.sc E.depth6 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.width_params_exist, E.hAdmit, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) hChainA (hFa i).2.2.2.2 (nondegenerate_of_joint E X hX i)
    have hCoordDetermined : determinedBy (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact hCoordDetermined _ _ (congrFun hg ω)
  intro g hg
  rw [← ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming E.S g (E.combinedOutput a q X), hfix g hg]

theorem gram_le_of_joint_nondegeneracy : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (haData hsData : ι → ℕ)
      [∀ i, NeZero (haData i)] [∀ i, NeZero (hsData i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (haData i))
      (D : ∀ i, SampleDomain → ResidueVector E.w.D (hsData i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (a i) (haData i)) →
      (∀ i, E.SizeParams m s (hsData i)) → E.liftStable m r (E.Z ^ k')⁻¹ s → (∀ i, E.AdmissibleModulus m r (hsData i)) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate D → Uniform2 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      pairing2 (E.S.reduce2 (E.combinedOutput a haData X)) (E.S.reduce2 (E.combinedOutput (fun _ => s) hsData D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨indexBound, hI⟩ := ZetaTheory.ZeroDensityData2.ExistenceBounds.gram_gather_sum_fixed_le_norm_mul (L := L) κ (k + κ + 1)
  obtain ⟨mixedGatherRows, hM⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨0, max indexBound mixedGatherRows, ?_⟩
  intro E hE ι _ _ m r a s haData hsData _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) hsData D (fun ω i => X i ω)
    (E.S.reduce2 (E.combinedOutput a haData X)) hcard hFs hXD (mapped_sum_fixed_by_stabilizer E m a haData X hFa hX)
  have hXNormBound := hM E (hE.mono (le_max_right _ _)) m a haData X hcard hFa (nondegenerate_of_joint E X hX)
  have hr : norm2 (E.S.reduce2 (E.combinedOutput a haData X)) = norm2 (E.combinedOutput a haData X) :=
    ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S (E.combinedOutput a haData X)
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : E.Z ≠ 0 := by positivity
  rw [inner_comm]
  calc pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) hsData D)) (E.S.reduce2 (E.combinedOutput a haData X))
        ≤ norm2 (E.S.reduce2 (E.combinedOutput a haData X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ hZPos), mul_one]
theorem gram_le_after_box_add_common_sum : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (haData hQuotSize2 hsData : ι → ℕ)
      [∀ i, NeZero (haData i)] [∀ i, NeZero (hQuotSize2 i)] [∀ i, NeZero (hsData i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (haData i))
      (W : ∀ i, SampleDomain → ResidueVector E.w.D (hQuotSize2 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (hsData i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (a i) (haData i)) →
      (∀ i, E.SizeParams m (c i) (hQuotSize2 i)) → (∀ i, E.SizeParams m s (hsData i)) → E.liftStable m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AdmissibleModulus m r (hsData i)) → E.jointlyNondegenerate X → E.jointlyNondegenerate W → E.jointlyNondegenerate D →
      Uniform2 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      pairing2 (E.S.reduce2 (E.combinedOutput a haData X)) (E.S.reduce2 (E.combinedOutput c hQuotSize2 W)) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput a haData X ⊞₂ E.combinedOutput (fun _ => s) hsData D)) (E.S.reduce2 (E.combinedOutput c hQuotSize2 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', hKPrimeSpec, hO⟩ := gram_le_of_joint_nondegeneracy (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := gathered_sum_gram_lower_bound (L := L) κ (2 * (k + κ + 5))
  obtain ⟨depth6, hR⟩ := mapped_sum_gram_lower_bound (L := L) κ (k + 1)
  obtain ⟨mixedGatherRows, hM⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨k', max (max hKPrimeSpec cN) (max depth6 mixedGatherRows), ?_⟩
  intro E hE ι _ _ m r a c s haData hQuotSize2 hsData _ _ _ X W D hcard hr hFa hFc hFs hRs hWeights hX hW hD hXD
  have hOEstimate := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s haData hsData X D hcard hr hFa hFs hRs
    hWeights hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) haData hsData X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c hsData hQuotSize2 D W hcard
    hcard hFs hFc hD hW
  have hERight := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXNormBound := hM E hERight m a haData X hcard hFa (nondegenerate_of_joint E X hX)
  have hDEstimate := hM E hERight m (fun _ => s) hsData D hcard hFs (nondegenerate_of_joint E D hD)
  have hWEstimate := hM E hERight m c hQuotSize2 W hcard hFc (nondegenerate_of_joint E W hW)
  set A := E.combinedOutput a haData X with hAEq5
  set S := E.combinedOutput (fun _ => s) hsData D with hSEq3
  set C := E.combinedOutput c hQuotSize2 W with hCEq
  set K := k + κ + 5 with hK
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hInvZPowPos : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at hOEstimate hN'
  have hsq := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S A S
  have hSumDistNonneg : 0 ≤ dist (E.S.reduce2 (A ⊞₂ S)) (E.S.reduce2 A ⊞₂ E.S.reduce2 S) := dist_nonneg
  have hd : dist (E.S.reduce2 (A ⊞₂ S)) (E.S.reduce2 A ⊞₂ E.S.reduce2 S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra hCompatibility
    have hcon := not_le.mp hCompatibility
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have hNormMapA : norm2 (E.S.reduce2 A) = norm2 A := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S A
  have hNormMapS : norm2 (E.S.reduce2 S) = norm2 S := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S S
  have hNormMapC : norm2 (E.S.reduce2 C) = norm2 C := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S C
  have hNormMapSumLe : norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) ≤ norm2 (E.S.reduce2 A) + norm2 (E.S.reduce2 S) := by
    have hb := dist_box_eq_of_compatible (E.S.reduce2 A) (E.S.reduce2 S) 0 0
    rwa [box_zero] at hb
  have hd' : dist (E.S.reduce2 A ⊞₂ E.S.reduce2 S) (E.S.reduce2 (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have hMapCAux := gram_lower_bound_of_dist_le2 (x := E.S.reduce2 C) hd'
  have hsup := inner_box_left_of_compatible (E.S.reduce2 C) (E.S.reduce2 A) (E.S.reduce2 S)
  rw [inner_comm (E.S.reduce2 C) (E.S.reduce2 A), inner_comm (E.S.reduce2 C) (E.S.reduce2 S)] at hsup
  rw [inner_comm (E.S.reduce2 C) (E.S.reduce2 (A ⊞₂ S))] at hMapCAux
  have hInnerDiff : pairing2 (E.S.reduce2 C) (E.S.reduce2 A ⊞₂ E.S.reduce2 S) - 2 * (E.Z ^ K)⁻¹ *
      (norm2 (E.S.reduce2 C) + 2 * norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) + 2 * (E.Z ^ K)⁻¹) ≤ pairing2 (E.S.reduce2 (A ⊞₂ S)) (E.S.reduce2 C) :=
    hMapCAux
  rw [inner_comm (E.S.reduce2 C) (E.S.reduce2 A ⊞₂ E.S.reduce2 S)] at hInnerDiff
  set t := (E.Z ^ k)⁻¹ with ht
  have htPos : 0 < t := by positivity
  have hZPowSuccPos : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have hInvPowMulEq : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have hInvPowSuccEq : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have hInvFourthLe : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hDataZ) 4
  have hInvZLe : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hDataZ
  have hInvLeOne2 : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have hNormMapCLe : norm2 (E.S.reduce2 C) ≤ E.Z ^ (κ + 1) := by rw [hNormMapC]; exact hWEstimate
  have hny : norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) ≤ 2 * E.Z ^ (κ + 1) := by rw [hNormMapA, hNormMapS] at hNormMapSumLe; linarith
  have hNormMapCNonneg : 0 ≤ norm2 (E.S.reduce2 C) := dist_nonneg
  have hy0 : 0 ≤ norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) := dist_nonneg
  have hScaledNormErrorLe : 2 * (E.Z ^ K)⁻¹ * (norm2 (E.S.reduce2 C) + 2 * norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have hTwoLeZPow : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : norm2 (E.S.reduce2 C) + 2 * norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hScaledNormErrorLe2 : 2 * (E.Z ^ K)⁻¹ * (norm2 (E.S.reduce2 C) + 2 * norm2 (E.S.reduce2 A ⊞₂ E.S.reduce2 S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← hInvPowMulEq]; linarith
  rw [hInvPowSuccEq] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left hInvFourthLe htPos.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hInvZLe htPos.le
    nlinarith
  linarith

end GatheredGramBounds

end ZetaTheory.ZeroDensityData2

end
