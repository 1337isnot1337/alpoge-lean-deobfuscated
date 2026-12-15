/- Reading edition
Bounds the distance between a cone point and its stabilizer projection using an
approximation error of mismatch rate and prime log size. Also checks a numerical
inequality for regime parameters.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.C.ConeProjectionAndNondegeneracy
import P.AuxiliaryBounds.C.ConeStabilityUnderPerturbation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : ResidueClosureModel (P : ℕ)} [W.IsDense] {D : WeightedSupportData W}
  (hScheme : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}

theorem dist_cone_proj_le (w : Setup2 L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : σ → SampleDomain → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (hTauBound7 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.Bounds5 P n τ' E V) :
    dist (Cone.coneSum2 hScheme n A fun o α => E α o) (stabilizerProj (fun o α => V α o) (Cone.coneSum2 hScheme n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * hKBound6 (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  cone_dist_conditional_le hScheme hA hGammaLe10 hE.1 (Loc.stack hV) (f := fun α z => w.primePowerReduction P n (z α)) hTauBound7 hτ₁ fun α => hE.2 α

end Core

theorem log_growth_poly_le (w : Setup2 L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S) (hG : 1 ≤ G)
    (hLogBound28 : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.supportedSet * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hLogGSqNonneg : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.supportedSet * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.supportedSet * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end ZeroEstimates.Field.Quantitative2
