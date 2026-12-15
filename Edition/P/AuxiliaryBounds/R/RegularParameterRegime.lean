/- Reading edition
Defines a regular parameter regime combining structural conditions, uniform box bounds and
constant size, then derives growth regularity, monotonicity in the exponent, and size
parameter bounds for uniform moduli.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.I.IteratedRampDefectBound
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.AuxiliaryBounds.R.RegimeParameterConsequencesPart2
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def FieldRegimeParams (κ : ℕ) (ω : PrimeWeights2) (g : ExtendedGridPoint) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  RegimeParams κ ω g Lp m h k Y ℓ S G wd ∧ w.HasVanishingLift ω Y (S ^ κ)⁻¹ ∧ w.supportedSet ≤ ℓ

variable {w} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem params_bounds (hR : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.hBaseBound9]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.hKappaBound10] : κ ≠ 0)
    linarith [hC.hEllSqBound, hC.hBaseBound9]
  have hPowerLowerBound : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.hKappaBound10])
  exact ⟨hℓ, hm1, hPowerLowerBound.trans hC.hMPowLe3⟩

private theorem one_le_field_constant4 (hR : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.supportedSet := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem FieldRegimeParams.growth_scale (hR : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) : w.GrowthScale ω S G := by
  obtain ⟨hℓ, -, hPowerLowerBound⟩ := params_bounds hR
  have hc := one_le_field_constant4 hR
  refine ⟨hR.1.growth_scale, hR.2.1.supported4, ?_⟩
  have : w.supportedSet ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem FieldRegimeParams.mono {κ' : ℕ} (hR : w.FieldRegimeParams κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.growth_scale.1
  refine ⟨hR.1.mono hκ hκκ', Setup2.HasVanishingLift.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem FieldRegimeParams.size_params_and_prime_power_bound (hR : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : IsAdmissibleModulus κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.SizeParams ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, hJointProperty⟩ := ParameterBounds4.size_params_and_prime_power_bound hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, hJointProperty⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem FieldRegimeParams.card_mul_m_mul_sq_le (hR : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, hPowerLowerBound⟩ := params_bounds hR
  have hEllNonneg : 0 ≤ ℓ := by linarith [hR.1.hBaseBound9]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_index_le_scale.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hEllNonneg hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end Setup2

end ZeroEstimates.Field.Quantitative2
