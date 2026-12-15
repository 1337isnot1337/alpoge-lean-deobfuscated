/- Reading edition
Bounds the self-energy of a bounded grid step at positive scale and derives a squared norm
estimate for stacked approximants on nondegenerate inputs.
-/

module

public import P.Zeta.I.IntegerGridProfiles
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyConstructions
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.PositiveScaleEnergy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem positive_step_self_energy_le {P : WeightSystem} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (hEtaLe : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.withinBounds m 0 (MatrixExpBound.topScaleIndex η)) : crossEnergy n (P.toBoundedStep h η) (P.toBoundedStep h η) ≤ m := by
  have hPairingLevelEq : crossEnergy n (P.toBoundedStep h η) (P.toBoundedStep h η) = crossEnergy m (P.toBoundedStep h η) (P.toBoundedStep h η) := by
    unfold crossEnergy
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.toBoundedStep h η j μ = 0 := by
      intro μ
      unfold WeightSystem.toBoundedStep
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [hPairingLevelEq]
  let g : ZeroEstimates.ExtendedGridPoint := ⟨h, η, (MatrixExpBound.topScaleIndex η).toNat, hh, hη, hEtaLe⟩
  have hBoundedStep : g.IsBandConstant (P.toBoundedStep h η) := WeightSystem.toBoundedStep_adapted hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.toBoundedStep h η j μ ≤ 1 := by
    intro j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (WeightSystem.toBoundedStep_isBounded hP h η).1
  refine (selfPairing_le hBoundedStep h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((MatrixExpBound.topScaleIndex η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold MatrixExpBound.topScaleIndex
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hToNatMulLe : ((MatrixExpBound.topScaleIndex η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((MatrixExpBound.topScaleIndex η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem positive_scale_stack_norm_sq_le {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → WeightSystem} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (hEtaLe : η ≤ 1 / 50) (hmn : m ≤ sc.n)
    (ha : ∀ α, (a α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) (ζ : ∀ α, CellStableFamily w sc q ((a α).toBoundedStep h η))
    (hζ : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) (X : SampleDomain → ∀ _ : σ, ZMod q) (hX : Uniform2 X) :
    norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  have hYMem : ∀ α, (ζ α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 = ∑ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hBc.2 hYMem hYMem
  have hInvTLeOne : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have hNormYSqLe : ∀ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).norm_sq_eq_weighted_step_sum _ (hBc.1 α))).2
    have e2 := positive_step_self_energy_le (n := sc.n) hh hη hEtaLe hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => hNormYSqLe α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ZetaTheory.DefectVanishesOn.PositiveScaleEnergy
