/- Reading edition
States a uniform approximation property for the level j profile on (lo, hi], with height
bound hi times a power of T and error 1/T.
-/

module
public import P.ZeroEstimates.V.VanishingLiftScaleWitnesses
public import P.ZeroEstimates.Q.QuantitativeApproximationPredicates
public import P.ZeroEstimates.U.UniformGluedIntervalProfileCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def IntervalProfileApproximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    w.GrowthScale ω S G → w.supportedSet ≤ T → 100 ≤ T → T ^ c ≤ S → w.HasVanishingLift ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ j → j ≤ n → 1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => glue2 j (Set.Ioc lo hi)) β (fun _ => q) (hi * T ^ c) T⁻¹

end ZeroEstimates.Field.Quantitative2
