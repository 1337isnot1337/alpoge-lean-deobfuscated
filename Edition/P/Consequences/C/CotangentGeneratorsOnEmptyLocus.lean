/- Reading edition
Reinterprets logarithmic form coefficients as cotangent generators for the equation 1 = 0,
preserves their size bound and defines an auxiliary growth bound.
-/

module
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial GeneratedCotangent2
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def importedLogForms.Interface (ω : importedLogForms ρ) :
    CotangentGenerators fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  mvPolynomial_of_separately_polynomial _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem DataOfSize2.Interface {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : importedLogForms ρ}
    (h : DataOfSize2 g θ ρ ω) : GeneratedCotangent2.DataOfSize2 g θ _ ω.Interface := by
  obtain ⟨h1, h2, -, h4, h5, h6, -, hAuxBound⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6, fun _ => ⟨1, ArithmeticCore.V.Vojta.bounded_one g, map_one _⟩, hAuxBound⟩
  simp only [Fintype.card_unit]
  omega

def cotangentGrowthBound (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (Vojta.tripleGrowthOfTower G m + 1)

end ArithmeticResults.LogCotangent2
