/- Reading edition
Combines supply families for the capped and indicator profiles through the shear
construction to approximate the next tiered supply, with error proportional to 5m and
√(κ(m+1)).
-/

module

public import P.Zeta.T.TieredProfileProperties
public import P.Zeta.A.ApproximantSupply
public import P.Zeta.R.ReweightProductStackApprox
public import P.Zeta.S.SingleCoordinateInterpolation
public import P.Zeta.S.SupplyStepAssembly
public import P.Zeta.S.SupplyUniquenessUpToError
public import P.Zeta.S.SupplyExistenceBelowWindow
public import P.Zeta.C.CappedProfileAdmissibility
public import P.Zeta.T.TierRatioIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem supply_refinement_step {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {κ m k d Q q' i₀ kl logTwoSteps : ℕ} [NeZero Q]
    [NeZero q'] (hKAddSuccDEqM : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + logTwoSteps ≤ g.K) (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hBalance6 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQCondition2 : IsGoodModulus w sc g i₀ kl logTwoSteps m Q) (hsq : IsGoodModulus w sc g i₀ kl logTwoSteps m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (iteratedTierProfile g i₀ kl logTwoSteps m d α.2))
    (ζ₂ : ∀ β : CoordIndex2 κ k, CellStableFamily w sc q' (windowIndicatorSum g i₀ kl logTwoSteps β))
    (ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (iteratedTierProfile g i₀ kl logTwoSteps m (d + 1) α.2))
    (h₁ : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) (h₂ : ∀ β, PrimePowerApproximation.CellApproximationBounds (ζ₂ β)) (h : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) :
    TransferCertificate.ControlledApprox (shearedSum2 (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ₁ α).toStructuralData))
        (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ₂ β).toStructuralData))))
      (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
      (5 * m * (PrimePowerApproximation.lowDigitSum sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have hKLeM : k ≤ m := by omega
  obtain ⟨hParameterBounds, ha, hb⟩ := SupplyStepAssembly.tierRatio_identities hKAddSuccDEqM
  obtain ⟨hTLower, hEOverT, he0⟩ := SupplyStepAssembly.low_digit_sum_bounds hT
  have key := SupplyStepAssembly.shearedSum_controlled (w := w) (Q := Q) (q' := q') hKLeM (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (tierRatio m k) (1 - tierRatio m k) ha hb
    (F := fun α => (ζ₁ α).toStructuralData) (H := fun α => (ζ α).toStructuralData) (G := fun β => (ζ₂ β).toStructuralData)
    (e := fun _ => PrimePowerApproximation.lowDigitSum sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (CoordIndex2 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' hXPrime
    have hUpIndexLeK : ((SupplyStepAssembly.up hKLeM β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, hSqrtLe, hle, hbase, hBaseAux⟩ := iteratedTier_step_split (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hKAddSuccDEqM hUpIndexLeK
    obtain ⟨hUpMem, hUpCondition, hUpBound, hUpAux⟩ := SupplyStepAssembly.capped_and_indicator_admissible (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps)
      (n := sc.n) hK hmn hKAddSuccDEqM hUpIndexLeK
    obtain ⟨hBaseK, htS, hLastK⟩ := rowWindow_admissible (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hK (n := sc.n) (k := k)
      (row := (SupplyStepAssembly.up hKLeM β).2) (by omega)
    obtain ⟨hKFirstBound, hKSecondBound, hLastM⟩ := rowWindow_admissible (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hK (n := sc.n) (k := m)
      (row := (SupplyStepAssembly.up hKLeM β).2) hmn
    obtain ⟨-, -, hUpResult⟩ := iteratedTier_admissible (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hK hmn d (SupplyStepAssembly.up hKLeM β).2
    have htop : ∀ j μ, capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) (SupplyStepAssembly.up hKLeM β).2 j μ +
        (1 - tierRatio m k) * unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) (SupplyStepAssembly.up hKLeM β).2 j μ ≤
        rowWindow g i₀ kl logTwoSteps m (SupplyStepAssembly.up hKLeM β).2 j μ := fun j μ => by
      have h := hUpResult j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have hZeroOr : ∀ j μ, unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) (SupplyStepAssembly.up hKLeM β).2 j μ = 0 ∨
        unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) (SupplyStepAssembly.up hKLeM β).2 j μ = 1 := fun j μ => by
      unfold unitWeightIndicator
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = iteratedTierProfile g i₀ kl logTwoSteps m d (SupplyStepAssembly.up hKLeM β).2 →
        a₀ = iteratedTierProfile g i₀ kl logTwoSteps m (d + 1) (SupplyStepAssembly.up hKLeM β).2 →
        ∀ (z₁ : CellStableFamily w sc Q a₁) (z : CellStableFamily w sc Q a₀), PrimePowerApproximation.CellApproximationBounds z₁ → PrimePowerApproximation.CellApproximationBounds z →
        dist (stabilizerProj Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - tierRatio m k) • (ζ₂ β).Y X') ⊞₂
          tierRatio m k • partitionValue w.A.toEquivariantModel X')) (z.Y Z) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [hSqrtLe] at h0
      subst h1 h0
      exact BlockIndex3.ProductInterpolation.interpolation_dist_le hParameterBounds hT hBalance6 ⟨hUpMem, hBaseK, hUpCondition, hKFirstBound⟩ ⟨hUpBound, htS, hUpAux, hKSecondBound⟩ hLastK hZeroOr
        hLastM hle hbase hBaseAux htop (SupplyStepAssembly.supply_exists_of_le_rowWindow hmn hK hQCondition2 hsq _) hq hQ hz₁ (h₂ β) hz hXPrime
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) hTLower
  · intro α hα X hX
    exact le_trans (SupplyStepAssembly.supply_controlled_of_same_profile hT hBalance6 hmn hK hQCondition2 hQ d α.2 rfl
      (iteratedTier_succ_of_lt_row (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hKAddSuccDEqM hα) (ζ₁ α) (ζ α) X hX) hEOverT

end ZetaTheory.BlockIndex3.Supply
