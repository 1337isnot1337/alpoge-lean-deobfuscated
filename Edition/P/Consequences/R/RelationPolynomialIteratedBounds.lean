/- Reading edition
Defines linear forms and relation polynomials built from weighted variable combinations,
verifies their evaluation formula, and introduces nested iterates of a growth function
serving as degree and height bounds.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace RelationPolynomialBounds
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def tripleForm (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def weightedLinearForm2 (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def linearFormSubstitution (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (tripleForm ℓ)).toRingHom (weightedLinearForm2 t)

theorem aeval_linear_form_substitution {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (linearFormSubstitution ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [linearFormSubstitution, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (tripleForm ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [tripleForm]
    rw [← key]
    rfl
  · simp [weightedLinearForm2]

def coefficientGrowthBound (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def tripleGrowth (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def auxiliarySizeBound (G : ℕ → ℕ) (g : ℕ) : ℕ := tripleGrowth G g ^ g

def relationSizeBound (G : ℕ → ℕ) (g : ℕ) : ℕ := G (auxiliarySizeBound G g * g + tripleGrowth G g)

def nextStageBound (G : ℕ → ℕ) (g : ℕ) : ℕ := G (relationSizeBound G g)

def combinedStageBound (G : ℕ → ℕ) (g : ℕ) : ℕ := coefficientGrowthBound G (nextStageBound G g)

def finalRelationBound (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((combinedStageBound G g + 2) ^ (combinedStageBound G g + 4))

end RelationPolynomialBounds
end ArithmeticResults.LogCotangent2
