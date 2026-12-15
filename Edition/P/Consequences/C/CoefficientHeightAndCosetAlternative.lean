/- Reading edition
Defines the sum of logarithmic coefficient heights and a height bound allowing an
exceptional translate of an infinite subgroup contained in the prescribed locus.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

def coeffHeight2 {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def importedCosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous2 σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
      P.Has2 (fun l => algebraMap F E (z l)) → P.On2 σ →
      (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount2 z + ∑ i, coeffHeight2 (ρ i) + ∑ i, coeffHeight2 (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight2 (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end ArithmeticResults.LogCotangent2
