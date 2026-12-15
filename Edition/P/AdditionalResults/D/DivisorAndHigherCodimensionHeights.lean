/- Reading edition
Formulates height inequalities for reduced divisors and systems with common zeros in
codimension at least two, allowing exceptional translates and discriminant-dependent
errors.
-/

import P.AdditionalResults.A.AbelianCosetAndHeightStatements
import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.GeneratedCotangent2

def ReducedDivisorHeightBound : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1))
    (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → (∃ P y, c.RepresentsPoint P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.RepresentsPoint P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.RepresentsPoint P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : Ground2) [NumberField F] (h : K ≤ F)
      (P : A.RationalPoint2 (algebraMap K Algebraic2)) (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) →
      (∃ H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logCoordinateRadical z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def CodimensionTwoHeightBound : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.RepresentsPoint P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : Ground2) [NumberField F] (h : K ≤ F)
      (P : A.RationalPoint2 (algebraMap K Algebraic2)) (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) →
      (∃ H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting2
