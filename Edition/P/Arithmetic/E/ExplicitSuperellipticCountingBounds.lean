/- Reading edition
Defines parameterized counting bounds for general and split superelliptic equations and
formulas converting bounds across field degrees and normalized root configurations.
-/

module
public import P.Arithmetic.S.SuperellipticPointCountingFramework

@[expose] public section

namespace ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2

open NumberField Height Real Module Polynomial ArithmeticCore.ReciprocalDifferenceHeights

def SuperellipticPointCountBound (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, AdjustedHyperbolic N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (superellipticPoints2 N f).encard ≤ B N s d

def SplitPointCountBound (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, Hyperbolic2 N (k + 2) → SplitPointCountBoundAt N k e (S N k e)

def PowerClassCardBoundAt (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ →
    ∀ (x₀ : L) (Y : Finset L), rootDifferenceProduct4 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, rootDifferenceProduct4 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * rootDifferenceProduct4 ρ x₀ = rootDifferenceProduct4 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + rootHeightSum2 ρ + e)) →
      Y.card ≤ B

def UpperPointCountBound (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, Hyperbolic2 N (k + 2) → PowerClassCardBoundAt N k e K (U N k e K)

def pointBoundFromSplit (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def degreeSummedCardBound (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2
