/- Reading edition
For number-field data, bounds digit model norms by S² and deduces approximation-quality
statements for rational points whose local images are close to model points at most
weighted primes.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
import P.AuxiliaryBounds.T.TruncationLogarithmicBounds
import P.AuxiliaryBounds.G.GaloisPrimeReductionAssembly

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

theorem Setup2.model_norm_le_sq (w : Setup2 L) {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ht : w.ShiftChainCondition ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    norm2 (w.toBase5.coneSum2 P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.toBase5.norm_cone_sum_le P (ω.primeGe P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hCardLogLe : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl hNLogNonneg hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt hCardLogLe
      _ = S := Real.sqrt_mul_self hS0
  calc norm2 (w.toBase5.coneSum2 P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem Setup2.approximation_of_rat_and_local_bounds (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ht : w.ShiftChainCondition ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (hNuLeSSq : ν ≤ S ^ 2)
    (hNormLeNu : ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun o α => E α o) →
      norm2 (w.toBase5.coneSum2 P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.Bounds5 P n (4 * tau2 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (hSumLe23 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasWeightedApproxAtRadius ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hInvSLe : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.hasWeightedApprox_of_pointwise hreg ht hy hν hNuLeSSq hNormLeNu E hE hg (by linarith) hSumLe23 hApproxForMost
  obtain ⟨y', f, hy', hErrorNonneg19, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) hSumLe23
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, hErrorNonneg19, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem Setup2.rational_approx_of_local_closeness (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ht : w.ShiftChainCondition ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.Bounds5 P n (4 * tau2 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hSumLe23 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasWeightedApprox ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hInvSLe : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.hasWeightedApprox_of_pointwise hreg ht hy hν le_rfl (fun P hP E' hEMem => w.model_norm_le_sq ht hP hEMem) E hE hg he
    hSumLe23 hApproxForMost
  obtain ⟨y', f, hy', hErrorNonneg19, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, hErrorNonneg19, hsum, hd⟩
  have hA := twenty_nu_sqrt_log_le hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end ZeroEstimates.Field.Quantitative2
