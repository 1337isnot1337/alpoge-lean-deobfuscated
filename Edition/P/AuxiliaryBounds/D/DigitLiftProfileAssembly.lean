/- Reading edition
Shows each integer digit pair is determined by its restriction to source digit indices,
then combines profile hypotheses and numeric bounds on Y, N′ and S into a lifted digit
estimate.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevGeneralPositionSetup
public import P.AuxiliaryBounds.P.PackedDigitCoordinates
public import P.ZeroEstimates.S.ShortPrimeIntervalErrorEstimates
public import P.AuxiliaryBounds.T.ThresholdSubtractionAndGramIdentity
public import P.AuxiliaryBounds.P.PartitionNormBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}

theorem integerDigitPair_determinedBy_restrict (Y N' : ℕ) (i : Fin 2) : determinedBy (integerDigitPair Y N' i) (restrictTo (sourceDigitIndices Y N')) := by
  intro a b hab
  have h0 : a (digitIndex Y 0) = b (digitIndex Y 0) := congrFun hab ⟨digitIndex Y 0, by simp [sourceDigitIndices]⟩
  have h1 : a (digitIndex N' 1) = b (digitIndex N' 1) := congrFun hab ⟨digitIndex N' 1, by simp [sourceDigitIndices]⟩
  have h2 : a (digitIndex N' 2) = b (digitIndex N' 2) := congrFun hab ⟨digitIndex N' 2, by simp [sourceDigitIndices]⟩
  fin_cases i <;> simp [integerDigitPair, packedDigitValue, digitDifference, lift2, PrimeCoordinates.coord2, h0, h1, h2]

theorem digit_lift_profile_estimate (system : Scheme2 D) (hw : StandardWindowConventions) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ProfileHypotheses t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hYLeP : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (hPowLeN2 : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (hLogBound28 : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (hThreeBranchPos : 0 < LocalEstimates10.threeBranchMatrices Y S) (hThreeBranchLeY : LocalEstimates10.threeBranchMatrices Y S ≤ Y)
    (hPrimeGapLe : (p : ℝ) - Y ≤ ζ * LocalEstimates10.threeBranchMatrices Y S) (hζ : ζ ≤ 1) (hParameterBound8 : 0 ≤ ζ)
    (hPLower7 : 4 * LocalEstimates10.threeBranchMatrices Y S + k ≤ p) (hLiftCondition : 3 ≤ k) (hKtLeP : k * t ≤ p)
    (hτ : LocalEstimates10.totalLocalDefect p n N' ≤ 1 / 8) (hRatioLeOne4 : LocalEstimates10.globalMapDefect S p n Y N' ≤ 1) (hErrorTermNonneg3 : LocalEstimates10.entropyErrorScale S p n N' ≤ δ ^ 2 / 4)
    (hErrorLeDeltaSq : δ ^ 2 / 4 + 2 * LocalEstimates10.globalDefectError S p n Y N' + LocalEstimates10.inverseSumScale S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (hDeltaNonneg : 0 < δ) :
    ∃ firstCoord secondCoord : SampleDomain → ZMod (p ^ n), Bounds5 (LocalEstimates10.totalLocalDefect p n N') ![firstCoord, secondCoord] (integerDigitPair Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I)],
        Nonempty (ChebyshevPositionData system n firstCoord secondCoord t lam e S k i₀ om (sourceDigitIndices Y N') (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I)
          Y N' (LocalEstimates10.threeBranchMatrices Y S) (LocalEstimates10.inverseSumScale S k) (1 / k) δ S (LocalEstimates10.globalDefectError S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := exists_independent_reductions_close (m := p ^ n) hY hN hm hPowLeN2
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = LocalEstimates10.totalLocalDefect p n N' := by simp [LocalEstimates10.totalLocalDefect]
  rw [e₀] at h₁ h₂
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hTotalNonneg : 0 ≤ LocalEstimates10.inverseSumScale S k := by unfold LocalEstimates10.inverseSumScale; positivity
  have hIndepPair : Bounds5 (LocalEstimates10.totalLocalDefect p n N') ![E₁, E₂] (integerDigitPair Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → SampleDomain → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact Threshold.nondegenerate_cons_pair hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, hIndepPair, ?_⟩
  have hDepends : ∀ i, DependsOn (integerDigitPair Y N' i) ((sourceDigitIndices Y N' : Finset CoordSlot) : Set CoordSlot) := fun i =>
    Locality.dependsOn_of_determined (Locality.restrict_dependsOn _) (integerDigitPair_determinedBy_restrict Y N' i)
  have hSNonneg : (0 : ℝ) ≤ S + n + 2 := by positivity
  have hSymbolBound := pairConesNearFixed_of_approx system hDepends hIndepPair hτ hSNonneg
  have hHN : PairConesNearFixed system n (sourceDigitIndices Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (hSymbolBound a c ha hc ha' hc' v).mono hErrorTermNonneg3
  obtain ⟨hPartFirst, hPartSecond, -⟩ := partition_norms_le_sqrt_two_log W hY hN
  have hNormSucc : norm2 (partitionValue W (restrictTo (sourceDigitIndices Y N'))) + 1 ≤ S := by linarith
  have hNormLeS : ∀ v : ℤ, norm2 (partitionValue W (shiftedDigitCombination Y N' v)) ≤ S := fun v => by
    have := hPartSecond v
    linarith
  have hLocNonneg : 0 ≤ LocalEstimates10.globalMapDefect S p n Y N' := by unfold LocalEstimates10.globalMapDefect LocalEstimates10.totalLocalDefect; positivity
  have edges : ∀ v : ℤ, |v| ≤ LocalEstimates10.threeBranchMatrices Y S → |v + p - Y| ≤ 2 * LocalEstimates10.threeBranchMatrices Y S →
      Nonempty (ShearLiftData W n v E₁ E₂ (sourceDigitIndices Y N') (shiftedDigitCombination Y N' v) (shiftedDigitCombination Y N' (v + p))
        (LocalEstimates10.globalDefectError S p n Y N')) := by
    intro v hvLo hv'
    obtain ⟨L⟩ := exists_shiftedResidueDecomposition (H' := LocalEstimates10.threeBranchMatrices Y S) hY hN hYLeP hvLo hv' hQ hU hi h₁ h₂
    exact ShiftedResidueDecomposition.exists_shear_lift_data hY hN hYLeP hvLo hv' hThreeBranchLeY hQ hU hLocNonneg hRatioLeOne4 L W
  have hCard : (liftResidueSet p (LocalEstimates10.threeBranchMatrices Y S) k).card = k := by
    classical
    unfold liftResidueSet
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact Branching.reserved_block_card (by omega)
  have hInvKPos : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := exists_finite_direction_witness system hw h hU (N' := liftResidueSet p (LocalEstimates10.threeBranchMatrices Y S) k) (by omega) hInvKPos hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((liftResidueSet p (LocalEstimates10.threeBranchMatrices Y S) k).card : ℝ)⁻¹ + 1 / k) = LocalEstimates10.inverseSumScale S k := by
    rw [hCard]
    simp [LocalEstimates10.inverseSumScale, one_div]
  rw [eT] at T
  have hInvKLe : 1 / (k : ℝ) ≤ LocalEstimates10.inverseSumScale S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hKPos.le
    simp only [LocalEstimates10.inverseSumScale, one_div]
    nlinarith
  have hEventually : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.subgroupProj (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I)
        (stabilizerProj (restrictTo (sourceDigitIndices Y N')) (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W (sourceDigitIndices Y N')))
        (stabilizerProj (restrictTo (sourceDigitIndices Y N')) (stabilizerProj (restrictTo (sourceDigitIndices Y N')) (pairedCone system n (shiftedHalfA t lam e om n)
          (shiftedHalfB t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W (sourceDigitIndices Y N'))) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.eventually_dist_stabilizerProj_le (Locality.loc_restrict _) _ (by positivity)
  filter_upwards [hEventually] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      exists_uniform_multiplier_of_lifts := hU
      T := T
      hDeltaNonneg10 := hInvKLe
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      hNormBound23 := hNormSucc
      normLeM := hNormLeS
      ht := ht
      hH := hHN
      edges := edges
      hYLeP := hYLeP
      hPrimeGapLe := hPrimeGapLe
      hζ := hζ
      hPLower7 := hPLower7
      hLiftCondition := hLiftCondition
      hKtLeP := hKtLeP
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold LocalEstimates10.globalDefectError; positivity
      hErrorTermNonneg3 := by positivity
      hErrorLeDeltaSq := hErrorLeDeltaSq
      hδ1 := hδ1
      hDeltaNonneg := hDeltaNonneg.le
      hKLower10 := hInvKPos.le
      hParameterBound8 := hParameterBound8
      hThreeBranchPos := hThreeBranchPos }

end ZeroEstimates
