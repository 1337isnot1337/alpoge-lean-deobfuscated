/- Reading edition
Defines when integrality of a multiple forces integrality of a point, and states that
points of a finitely generated division group on a subvariety form finitely many cosets.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField MvPolynomial

def importedLogForms.importedGroupLaw.integralDivision {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} (G : ω.importedGroupLaw) : Prop :=
  ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (∀ t ∈ T, algebraMap k L t ∈ O) →
    ∀ (n : ℕ) (P : G.RationalPoint2 L) x y, n ≠ 0 → P.Has2 x → (n • P).Has2 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def finiteCosetIntersection : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 → G.integralDivision →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), Homogeneous2 σ →
    ∀ Γ Γ₀ : AddSubgroup (G.RationalPoint2 E), Γ₀.FG → (∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) →
      ∃ s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)), ∀ P, (P ∈ Γ ∧ P.On2 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

end ArithmeticResults.LogCotangent2
