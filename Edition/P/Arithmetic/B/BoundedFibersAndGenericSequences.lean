/- Reading edition
States that matched normalized maps admit choices with large cross-ratio height sums, and
that maps with many preperiodic points admit sequences avoiding any multihomogeneous
polynomial.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def CrossRatioHeightLowerBound : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ),
    f.MatchedGenerated → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.isPreperiodic (u i)) →
      (∀ s, pairwiseNonproportional (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ crossRatioHeightSum (choice f u s)

def ForGenericSequence : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, isMultihomogeneousNonzero G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ), ¬ f.preperiodicCountAtMost B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.isPreperiodic (u i)) ∧ ∀ s, pairwiseNonproportional (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end ArithmeticCore.UniformDegreeBound2
