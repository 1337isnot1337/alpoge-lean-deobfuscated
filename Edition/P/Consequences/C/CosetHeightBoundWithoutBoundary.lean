/- Reading edition
Defines bounds for subgroup size, extension degree and representative height when every
chart has empty boundary, with height controlled by the field discriminant.
-/

module
public import P.Consequences.E.EffectiveSubgroupAndCosetBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

def BoundaryFreeCosetHeightBound (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → (∀ b, ω.Λ b = ∅) → DataOfSize2 g θ ρ ω → G.LawsOfSize2 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint2 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.RationalPoint2 E) (n : ℕ) (z : Fin (r + 1) → F), P.On2 σ → n ≠ 0 →
      (n • P).Has2 (fun l => algebraMap F E (z l)) →
      ∃ (H : AddSubgroup (G.RationalPoint2 E)) (Q : G.RationalPoint2 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup2 (A (g + finrank ℚ F)) H ∧ Q.Has2 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On2 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end ArithmeticResults.LogCotangent2
