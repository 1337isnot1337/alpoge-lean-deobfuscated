/- Reading edition
Converts an approximation bound into a weaker existence bound whose radius grows with a
norm parameter, combining a scale regularity hypothesis with a pointwise size control on
weighted points.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.HasWeightedApprox.truncate2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ht : w.ShiftChainCondition ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.HasWeightedApprox ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (hNuLeSSq : ν ≤ S ^ 2)
    (hNormLeNu : ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun o α => E α o) →
      norm2 (w.toBase5.coneSum2 P n (a P) E) ≤ ν) :
    w.HasWeightedApproxAtRadius ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, hFSpec, hfe, hf⟩ := h
  have ht' := ht
  unfold Setup2.ShiftChainCondition at ht'
  classical
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.Bounds5 P n (tau2 S) (E P) V := by
    intro P hP
    have hEChoice : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [hEChoice]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hESpec2 : ∀ P ∈ ω.S, w.Bounds5 P n (4 * tau2 S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.approximation_of_rat_and_local_bounds hreg ht hy hR hν hNuLeSSq hNormLeNu E hESpec2 hFSpec he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.forMostGoodPrimes_zero_of_forall _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end ZeroEstimates.Field.Quantitative2
