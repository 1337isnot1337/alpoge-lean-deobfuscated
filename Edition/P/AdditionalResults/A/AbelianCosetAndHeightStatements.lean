/- Reading edition
Defines finite coset decompositions for finitely generated subgroup intersections and
discriminant-dependent height bounds for points outside infinite cosets contained in a
closed subset.
-/

import P.AdditionalResults.A.AbelianVarietyModelsAndArithmeticBounds

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def LogFiniteCosetDecomposition : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Γ.FG →
      ∃ s : Finset (A.RationalPoint2 (algebraMap K Algebraic2) × Subgroup (A.RationalPoint2 (algebraMap K Algebraic2))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def HeightBoundOffInfiniteCosets : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (m : ℕ) (c : A.importedCharts m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : Ground2) [NumberField F], K ≤ F →
      ∀ (P : A.RationalPoint2 (algebraMap K Algebraic2)) (z : Fin m → F), c.RepresentsPoint P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting2
