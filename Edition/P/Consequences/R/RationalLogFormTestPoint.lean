/- Reading edition
For an explicit point over a rational function field, shows derivations with rational
log-form values scale coordinates by rationals, coordinates are nonzero, and the point
satisfies the form condition.
-/

module
public import P.Consequences.L.LogFormHeightAndProximityStatements
public import P.Consequences.G.GenericTorusAndIdentityEquations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial SplitTorus TorusSurfaceExample ArithmeticCore.V.PairHeightApplications

namespace logFormTestPoint
variable {t : ℕ}

theorem exists_pointFactor_quotient (D : Derivation ℚ (RationalFunctionField t) (RationalFunctionField t))
    (hD : ∀ a, (forms2 ℚ t).value2 a 0 (genericTorusCoordinates t) D ∈ (algebraMap ℚ (RationalFunctionField t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (genericTorusCoordinates t l) = algebraMap ℚ _ q * genericTorusCoordinates t l := by
  have hVal2 : ∀ a, ∃ c : ℚ, D (variableUnit t a : RationalFunctionField t) = algebraMap ℚ _ c * variableUnit t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [genericTorusCoordinates, value_torus_coords_eq_log_derivative] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (variableUnit t a).ne_zero, mul_one]
  rcases index_cases l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [genericTorusCoordinates]⟩
  · obtain ⟨c, hc⟩ := hVal2 a
    exact ⟨c, by simpa only [genericTorusCoordinates, restrict_coordinates_unit_index] using hc⟩
  · obtain ⟨c, hc⟩ := hVal2 a
    refine ⟨-c, ?_⟩
    have h0 := (variableUnit t a).ne_zero
    simp only [genericTorusCoordinates, restrict_coordinates_inverse_index]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem testPoint_ne_zero (l : Fin (t + t + 1)) : genericTorusCoordinates t l ≠ 0 := by
  rcases index_cases l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [genericTorusCoordinates, (variableUnit t _).ne_zero]

end logFormTestPoint

open logFormTestPoint in
theorem testPoint_formsCondition (t : ℕ) : (forms2 ℚ t).HasRegularRatioDerivatives 0 (genericTorusCoordinates t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := exists_pointFactor_quotient D hD l
  obtain ⟨q, hq⟩ := exists_pointFactor_quotient D hD b
  have hb := testPoint_ne_zero (t := t) b
  have key : D (genericTorusCoordinates t l / genericTorusCoordinates t b) =
      algebraMap ℚ _ (p - q) * (genericTorusCoordinates t l / genericTorusCoordinates t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end ArithmeticResults.LogCotangent2
