/- Reading edition
Defines a criterion on logarithmic form values for finitely generated subgroups satisfying
a density condition and a finite field of definition property for their coordinates.
-/

module
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial

def DenseSubgroupLogFormCriterion (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 → p ω.Λ →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.InChart2 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ → ∀ Γ : AddSubgroup (G.RationalPoint2 E), Γ.FG →
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.Has2 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0) →
    ImageSpannedOverBase (fun (D : Derivation E K K) a => ω.value2 a o ξ D) fun _ => True

def FinitelyGeneratedFieldOfDefinition : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw) (E : Type) [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (Γ : AddSubgroup (G.RationalPoint2 E)), Γ.FG → ∃ F : IntermediateField k E, FiniteDimensional k F ∧
      ∀ γ ∈ Γ, ∀ x b, γ.Has2 x → x b = 1 → ∀ l, x l ∈ F

def FiniteCosetCoverReduction : Prop := ∀ p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop,
  DenseSubgroupLogFormCriterion p → SpecialisationsClosedUnderSubAdd → FiniteCosetDecompositionFor p

end ArithmeticResults.LogCotangent2
