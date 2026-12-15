/- Reading edition
Defines height bounds for points and translated points subject to homogeneous equations,
allowing an exception when an infinite subgroup translate satisfies those equations.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

def UniformPointHeightBound2 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), Homogeneous2 σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
      P.Has2 (fun l => algebraMap F E (z l)) → P.On2 σ →
      (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount2 z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def UniformDifferenceHeightBound2 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω →
    (∀ j l, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.RationalPoint2 E),
      P.Has2 (fun l => algebraMap F E (z l)) → Q.Has2 (fun l => algebraMap F' E (y l)) → (P - Q).On2 σ →
      (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).On2 σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount2 z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def eliminationGrowthBound (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end ArithmeticResults.LogCotangent2
