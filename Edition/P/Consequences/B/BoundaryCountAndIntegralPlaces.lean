/- Reading edition
Bounds the logarithmic norm sum of exceptional finite places by the boundary count and
proves nonnegativity of the boundary count and discriminant term.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.E.ExceptionalPlacesForIntegralCoordinates
public import P.Consequences.C.CoefficientHeightAndCosetAlternative

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SpecializationStatement
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem exists_integral_outside_boundary (ω : importedLogForms ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (hzoNeZero : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.boundaryCount2 z ∧
      ∀ u ∉ V, IntegralAtFinitePlace ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := CosetListReduction.exists_bad_places_boundary_count_bound ω z ho hzoNeZero 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem boundary_count_nonneg (ω : importedLogForms ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.boundaryCount2 z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end ArithmeticResults.LogCotangent2.SpecializationStatement
