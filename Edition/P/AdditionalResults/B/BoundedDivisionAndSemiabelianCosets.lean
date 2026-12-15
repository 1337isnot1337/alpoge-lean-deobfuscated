/- Reading edition
Defines degree and height bounds for coset representatives of abelian points with rational
powers and semiabelian points with a boundary contribution.
-/

import P.AdditionalResults.S.SemiabelianChartsAndHeightStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def BoundedDivisionCosetRepresentatives (α : ℕ → ℕ) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)))), ∀ (F : Ground2) [NumberField F], K ≤ F →
      ∀ (P : A.RationalPoint2 (algebraMap K Algebraic2)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.RepresentsPoint (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.RationalPoint2 (algebraMap K Algebraic2))
          (F' : Ground2) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.RepresentsPoint Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace AbelianGroupModel

def BoundedSemiabelianCosetRepresentatives (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K), ∃ (m : ℕ) (c : G.importedCharts m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.RationalPoint2)), ∀ (F : Ground2) [NumberField F], K ≤ F →
      ∀ (P : G.RationalPoint2) (z : Fin m → F), c.RepresentsPoint P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.RationalPoint2) (F' : Ground2) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.RepresentsPoint Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.boundaryLogNormSum z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianGroupModel
end AbelianSetting2
