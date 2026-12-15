/- Reading edition
Bounds the distance between pushed evaluations at two input pairs by √2 times the norm of
a prefix lift sum, assuming bounded digit profiles, modulus separation and rare reduction
mismatches.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions
public import P.Zeta.P.PrimeReductionComparison
public import P.Zeta.P.PrefixSumSymmetryAndDisjointness
public import P.Zeta.P.PushedEvalPathApproximation
public import P.Zeta.D.DistanceViaPrimeReductions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.PushedEvalPairDistanceBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem dist_pair_transform_le_of_rare_disagreement {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α))
    (hst : ∀ α, IsDecreasingProfile sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A₁ A₂ : SampleDomain → ∀ α, ZMod (Q α)) (h₁ : Uniform2 (pair2 X A₁))
    (h₂ : Uniform2 (pair2 X A₂)) {I I₁ : Finset CoordSlot} (hd : Disjoint I I₁)
    (hI : DependsOn (pair2 X A₁) (I : Set CoordSlot)) (hI₁ : DependsOn A₂ (I₁ : Set CoordSlot)) :
    sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 5 / 2) fun P =>
      ∀ E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
        (∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A₁)) (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A₂)) ≤
          Real.sqrt 2 * norm2 (prefixLiftSum (w := w) P ρ₀ A₁) + 4 * PrimePowerApproximation.lowDigitSum sc 3 := by
  have hP1 := PrimeReductionComparison.reduce_pushed_eval_close_to_core hScaled8 v hWitness ρ₀ hρ J hst hg hQ hQ' hLogBound28 hnm X A₁ h₁
  have hP2 := PrimeReductionComparison.reduce_pushed_eval_close_to_core hScaled8 v hWitness ρ₀ hρ J hst hg hQ hQ' hLogBound28 hnm X A₂ h₂
  have hT := PushedEvalPathApproximation.dist_le_reduced_dist_most_primes hScaled8
    (PushedEvalPathApproximation.pushed_eval_path_approx hScaled8 v ρ₀ hρ J hLogBound28 hnm X A₁ h₁)
    (PushedEvalPathApproximation.pushed_eval_path_approx hScaled8 v ρ₀ hρ J hLogBound28 hnm X A₂ h₂)
  have hDigitSumPartsLeHalf : PrimePowerApproximation.lowDigitSum sc 5 / 8 + PrimePowerApproximation.lowDigitSum sc 5 / 8 + PrimePowerApproximation.lowDigitSum sc 5 / 4 ≤ PrimePowerApproximation.lowDigitSum sc 5 / 2 := by linarith
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hP1 hP2) hT) hDigitSumPartsLeHalf ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE hEEstimate
  have d1 := h1 E hE hEEstimate
  have d2 := h2 E hE hEEstimate
  have hComparisonAtA := PushedEvalPathApproximation.prefix_sum_dist_of_disjoint_support (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have hDistBound : dist ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A₁))
      ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A₂)) ≤
      dist (prefixLiftSum (w := w) P ρ₀ A₁) (prefixLiftSum (w := w) P ρ₀ A₂) := by
    rw [(w.core P).isometry_pushforward.dist_eq]
    calc _ ≤ dist (framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v) (framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v) +
          dist (prefixLiftSum (w := w) P ρ₀ A₁) (prefixLiftSum (w := w) P ρ₀ A₂) := dist_box_eq_of_compatible _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.restrictValue P (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A₁)))
    ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A₁))
    ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A₂))
    (w.A.restrictValue P (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A₂)))
  rw [dist_comm ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A₂))] at h4
  linarith

end ZetaTheory.GradedFlag.PushedEvalPairDistanceBound
