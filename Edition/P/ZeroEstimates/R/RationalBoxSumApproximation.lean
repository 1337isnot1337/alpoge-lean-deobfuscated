/- Reading edition
Shows two rational points of bounded size admit a rational point near their box sum, with
height growing by about 10⁴·(R+R′+1)·log S, whose reductions stay close at most good
primes.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.ZeroEstimates.R.RationalBoxSumAndReductionBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

theorem exists_rat_box_sum_approx (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      ω.ForMostGoodPrimes δ fun P => dist (A.restrictValue P w) (A.restrictValue P y ⊞₂ A.restrictValue P z) ≤ δ ∧
        dist y z ≤ dist (A.restrictValue P y) (A.restrictValue P z) + δ := by
  obtain ⟨w, h1, h2, -, h3⟩ := exists_rat_sum_approx hA ω hS hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨w, h1, h2, h3⟩

end ZeroEstimates
