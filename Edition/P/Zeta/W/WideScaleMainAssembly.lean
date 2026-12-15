/- Reading edition
States the main wide-scale estimate with several constants and assembles it by combining
previously proved regime, domination, lifting and error assembly results.
-/

module
public import P.Zeta.A.ApproximationRegimeBound
public import P.Zeta.W.WideScaleDominationBound
public import P.Zeta.L.LiftedWideApproximation
public import P.Zeta.W.WideErrorAssembly
public import P.Zeta.T.ThreePointCombinationMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def wideScaleMainClaim : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z : ℝ} {R₀ : ℕ} {Θ radius3 US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    ParameterSet h η β r k₀ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → 1 ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) + C * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ → shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ segmentDegree β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : GridParameters Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (HasUniformPathApproximation (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (R₀ / (scaledHeight2 h * shiftedLevelCount β r) + C₁ * (Real.sqrt (segmentDegree β r + 1) * o + deltaR + 1))
      ((∑ l, (levelFraction β r l : ℝ)) * D + C₁ * scaledHeight2 h * shiftedLevelCount β r * (segmentDegree β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (scaledHeight2 h * shiftedLevelCount β r) + C₁ * (segmentDegree β r + 1) ^ 2 * S₁ ^ 6 * Real.log scaleR)
      (C₁ * (Real.sqrt (segmentDegree β r + 1) * o + deltaR + 1 / (scaledHeight2 h * shiftedLevelCount β r)))) ∧
    AsympMonotone (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) S 2 (2 / (scaledHeight2 h * shiftedLevelCount β r)) ∧
    (PrimePowerApproximation.UniformStackApproximation sc (fun x : GridParameters Φ β r => (liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η)
      (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * segmentDegree β r)
      (δ + C₂ * PrimePowerApproximation.lowDigitSum sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (segmentDegree β r + 1) * o + C₂ * deltaR)) ∧
    (radius3 ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.VanishingWeights sc q ((stepFamily α).toBoundedStep h η),
      ControlledApprox s.y (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : GridParameters Φ β r, w.VanishingWeights sc q' ((liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η),
        ControlledApprox (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (StructuralData.stack fun x => (J' x).toRationalApproximantFamily.toStructuralData)
          ((C₃ * ε + C₃ * PrimePowerApproximation.lowDigitSum sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (segmentDegree β r + 1) * o + C₃ * deltaR) * Real.sqrt (Fintype.card (GridParameters Φ β r)) + C₃ * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR) + 1 / (scaledHeight2 h * shiftedLevelCount β r) + PrimePowerApproximation.lowDigitSum sc 7))) ∧
    (∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
      Le liftAdd (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (StructuralData.stack fun x => (ζ x).toStructuralData)
        ((8 * δ₁ + C₄ * PrimePowerApproximation.lowDigitSum sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (segmentDegree β r + 1) * o + C₄ * deltaR +
          C₄ * (segmentDegree β r + 1) * (e + Λ * ZeroEstimates.hKBound6 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (GridParameters Φ β r))))

theorem wide_scale_main : wideScaleMainClaim := by
  obtain ⟨C₁, h₁⟩ := approx_regime_bound
  obtain ⟨c₂, C₂, h₂⟩ := wide_domination
  obtain ⟨c₃, C₃, h₃⟩ := lifted_wide_approx
  obtain ⟨c₄, C₄, h₄⟩ := wide_error_assembly
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z R₀ Θ radius3 US zc q₂ _ ε
    hN hT s hq hqAux11 envData hz hOneLeZ5 hR₀ hScaleBound35 hS₁ hD hSizePos2 hS1 scaleData hUUpper3 hLogSumLe7 hq₂ hWeight hqBound7 hLogProdLe
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ segmentDegree β r + 1 := by positivity
  have ha : 0 ≤ scaledHeight2 h * shiftedLevelCount β r := by
    have := hN.h_pos
    unfold scaledHeight2
    positivity
  have key : ∀ exponent15 : ℝ, exponent15 ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ exponent15 ≤ (q' : ℝ) ∧ scaledHeight2 h * shiftedLevelCount β r * (exponent15 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) +
          exponent15 * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        exponent15 * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ := by
    intro exponent15 hFactorLe
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactorLe hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFactorLe (Nat.cast_nonneg (shiftedLevelCount β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hOneLeT hFactorLe) hqAux11, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactorLe (Real.sqrt_nonneg (segmentDegree β r + 1)))
      (by linarith [scaleData.oNonneg] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) scaleData.env.threshold_le_half
  have hTPowCFourLeMax : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ hOneLeT (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have hScaledQTwoLeQOne : 4 ^ segmentDegree β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT hOneLeH s hq k₁.1 envData hz hOneLeZ5 k₁.2.1 hScaleBound35 k₁.2.2 hD hSizePos2 scaleData.oNonneg,
    asympMonotone_threePointCombination hN.h_pos hN.one_le_r R₀ _ hqBound7,
    h₂ hN hT s hq k₂.1 envData hz hOneLeZ5 k₂.2.1 hScaleBound35 k₂.2.2 hD (scaleData.mono (le_max_left _ _)) hUUpper3,
    fun hProductLe hProductAux => h₃ (ε := ε) hN hT s hq k₃.1 envData hz hProductLe hOneLeZ5 k₃.2.1 hScaleBound35 k₃.2.2 hD
      (scaleData.mono (le_trans (le_max_left _ _) (le_max_right _ _))) hProductAux,
    h₄ hN hT s hq k₄.1 envData hz hOneLeZ5 k₄.2.1 hScaleBound35 k₄.2.2 hD
      (scaleData.mono (le_trans (le_max_right _ _) (le_max_right _ _))) hLogSumLe7 hScaledQTwoLeQOne hWeight hqBound7 hLogProdLe⟩

end ZetaTheory.SieveParams
