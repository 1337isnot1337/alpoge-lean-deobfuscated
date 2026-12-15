/- Reading edition
Shows that the gap-reweighted scaled filter family on a single target grid satisfies a
Witt filtration condition for every frame choice, given logarithmic parameter bounds.
-/

module
public import P.Zeta.D.DigitLiftConstantExistence
public import P.Zeta.F.FoldAndEncodingBoundedApproximation
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.MonotoneStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem reweighted_filterFamily_witt_filtered {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {κ m modulus_eq_step_mul_succ2 C : ℕ} [NeZero modulus_eq_step_mul_succ2] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (hLogNPrimeLeTheta : Real.log modulus_eq_step_mul_succ2 ≤ Θ) (hLogTNonneg5 : Real.log sc.T ≤ Θ) :
    (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (TransferCertificate.reweight (gapWeight m 0 v) id
        (filterFamily (w := w) 0 v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) 0 v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTNeZero : sc.T ≠ 0 := hTPos.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr hTPos
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hThetaPos2 : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : SampleDomain → weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2, Uniform2 X → AuxiliaryTheory.PrimeCoordinates.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2) = modulus_eq_step_mul_succ2 ^ κ := by
      simp [weightedSimplex, CoordIndex2, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ modulus_eq_step_mul_succ2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus_eq_step_mul_succ2)
    have hLogIteratedBoundNonneg : 0 ≤ Real.log modulus_eq_step_mul_succ2 := Real.log_nonneg hN1
    calc AuxiliaryTheory.PrimeCoordinates.H X ≤ Real.log (Fintype.card (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2)) :=
          entropy_le_log_card hX.1
      _ = κ * Real.log modulus_eq_step_mul_succ2 := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ hLogNPrimeLeTheta hLogIteratedBoundNonneg hThetaNonneg
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have hDenomPos : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [hDeltaDef]; exact div_pos he0 hDenomPos
  have hDeltaLeInvT : δ ≤ (sc.T)⁻¹ := by
    rw [hDeltaDef]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := hDeltaLeInvT.trans (inv_le_one_of_one_le₀ (by linarith))
  have hMDeltaLeInvTDivFour : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [hDeltaDef, mul_div_assoc', div_le_div_iff₀ hDenomPos (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [hDeltaDef]; field_simp
    rw [this, Real.log_div (mul_pos hThetaPos2 hDenomPos).ne' he0.ne', Real.log_mul hThetaPos2.ne' hDenomPos.ne', Real.log_inv]
    ring
  have hLogThetaLe : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos hThetaPos2
  have hLogDenomLe : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos hDenomPos
  have hOneAddLogRatioNonneg : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) hOneAddLogRatioNonneg
  have hThetaLogRatioBound : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have hThetaPowLeRDivVarpi : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have hThetaPowLe : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right hThetaPowLe hϖ.le
    linarith
  have hThetaCubeLeEighth : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hThetaNonneg 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) 0 v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2)))
      ((nodeWeight v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((nodeWeight v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    ZetaTheory.ImportedBelow.exists_const_filtered_shift (w := w) (m := 0) v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2) (nodeWeight v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
    have hρ : ((gapWeight m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [gapWeight]
    obtain ⟨u₀, hUZero, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, hYProp5, -⟩ := exists_rat_near_partition w.additionLawsExistIff (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (nodeWeight v) • ((gapWeight m 0 v) • y), ?_, ?_⟩
    · refine (hUZero.box ((hy.range.smul (gapWeight m 0 v)).smul (nodeWeight v))).mono ?_
      have k : ((nodeWeight v : ℝ≥0) : ℝ) * (((gapWeight m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul hFactorLeFour (mul_le_mul (hρ.trans hm) hThetaLogRatioBound hr0 hThetaNonneg) (mul_nonneg (gapWeight m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((nodeWeight v) • ((filterFamily (w := w) 0 v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2)).Y X ⊞₂
          (gapWeight m 0 v) • partitionValue w.A.toEquivariantModel fun o => id (X o))) ≤ _
      rw [MetricCone.smul_box]
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      have e1 : dist u₀ ((nodeWeight v) • (filterFamily (w := w) 0 v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) modulus_eq_step_mul_succ2)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((nodeWeight v) • ((gapWeight m 0 v) • y)) ((nodeWeight v) • ((gapWeight m 0 v) • partitionValue w.A.toEquivariantModel fun o => id (X o))) ≤
          ((nodeWeight v : ℝ≥0) : ℝ) * (((gapWeight m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYProp5 (gapWeight m 0 v).2) (nodeWeight v).2
      have k : ((nodeWeight v : ℝ≥0) : ℝ) * (((gapWeight m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul hFactorLeFour (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (gapWeight m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, hYProp5, -⟩ := exists_rat_near_partition w.additionLawsExistIff (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X) ≤ _
      rw [MetricCone.dist_smul_smul, NNReal.coe_one, one_mul]
      exact hYProp5.trans hDeltaLeInvT

end ZetaTheory.BlockIndex3.Supply.MonotoneStep
