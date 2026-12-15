/- Reading edition
Defines a dimension bound, a nonvanishing Jacobian minor criterion at regular maximal
ideals and a construction of charts compatible with valuation subrings.
-/

module
public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open MvPolynomial ArithmeticCore.V.Vojta

def FGSubalgebraDimensionBound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
  A.FG → HasTrdeg2 k K n → ringKrullDim A ≤ n

def JacobianMinorAtRegularMaximal : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (n N : ℕ) (A : Subalgebra k K) (a : Fin N → A), Algebra.adjoin k (Set.range a) = ⊤ → HasTrdeg2 k K n →
    (∀ y : K, ∃ b s : K, b ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = b / s) → ∀ (m : Ideal A) [m.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime m) →
        ∃ (g : Fin (N - n) → MvPolynomial (Fin N) k) (e : Fin (N - n) ↪ Fin N),
          (∀ i, aeval a (g i) = 0) ∧ aeval a (Matrix.of fun i j => pderiv (e j) (g i)).det ∉ m

def JacobianMinorOfDimensionBound : Prop := FGSubalgebraDimensionBound → JacobianMinorAtRegularMaximal

def JacobianChartOfNonzeroMinor : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n N : ℕ) (y : Fin a → K) (x : Fin N → K),
  gen (Sum.elim y x) = ⊤ → ∀ (g : Fin (N - n) → MvPolynomial (Fin N) (gen y)) (e : Fin (N - n) ↪ Fin N),
    (∀ i, aeval x (g i) = 0) → aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det ≠ 0 →
      ∃ A : JacobianChart y n, ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, x i ∈ O) →
        (aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det)⁻¹ ∈ O → ∀ i, A.x i ∈ O

def AtlasExistenceOfJacobianCriteria : Prop := JacobianMinorAtRegularMaximal → JacobianChartOfNonzeroMinor → AtlasExistenceReduction

end ArithmeticCore.V.SchemeSetting2
