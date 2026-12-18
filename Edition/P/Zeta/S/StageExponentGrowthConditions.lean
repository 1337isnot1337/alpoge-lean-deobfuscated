/- Reading edition
Defines a stage exponent growth property, proves monotonicity in its second exponent
parameter, shows the exponent can be taken nonnegative, and introduces uniform good
modulus conditions and a two-valued exponent schedule.
-/

module
public import P.Zeta.P.ProfileConstructionInputStatements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

def StageGrowthAt (c₁ c₂ : ℝ) (c : ℕ) : Prop :=
  ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → UnitIntervalModel η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo (U + 30 * Real.log sc.T) zc →
    ScaleBounds7 c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : StageExpansion w sc h η m f e E ρ o ε,
      ∃ S' : StageExpansion w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) S.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

theorem stage_growth_at_mono {c₁ c₂ c₂' : ℝ} {c : ℕ} (hc : c₂ ≤ c₂') (hG : StageGrowthAt c₁ c₂ c) : StageGrowthAt c₁ c₂' c := by
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc a1 a2 a3 hExpLe hExpZeroEq hThetaPowLe a7 hLogSizeBound hSqExpLeTheta hRhoLeTheta hENonneg hELeTheta hEpsLe
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  exact hG Θ hΘ w sc h η m Λ f e e' G E ρ o ε lo U δ zc a1 a2 a3 hExpLe hExpZeroEq
    ((Real.rpow_le_rpow_of_exponent_le hOneLeTheta hc).trans hThetaPowLe) a7 hLogSizeBound hSqExpLeTheta hRhoLeTheta hENonneg hELeTheta
    (hEpsLe.trans (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (neg_le_neg hc)))

theorem exists_nonneg_stage_growth_exponent (hG : StageExponentGrowth) (c₁ : ℝ) : ∃ (c₂ : ℝ) (c : ℕ), 0 ≤ c₂ ∧ StageGrowthAt c₁ c₂ c := by
  obtain ⟨c₂, c, h⟩ := hG c₁
  exact ⟨max c₂ 0, c, le_max_right _ _, stage_growth_at_mono (le_max_left _ _) h⟩

def UniformGoodModuli (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (cS : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ sc.n → ∀ lo U : ℝ, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo U (m * Real.log 5 + cS * Real.log sc.T)

def plateauExponents (e₀ E : ℕ) : ℕ → ℕ := fun s => if s = 0 then e₀ else E

end ZetaTheory.ProfileFamilyConstruction
