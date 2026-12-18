/- Reading edition
Identifies the scalar height and the absolute log projective height of a nonzero
vector over a number field with the corresponding logarithmic heights divided by the
field degree. The vector height is projective, not affine.
-/

module
public import P.Roth.N.NormalizedHeightAndRadicalReductions

public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem projective_height_eq_log_height_div_finrank {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    absoluteLogProjectiveHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [absoluteLogProjectiveHeight, relativeMultiplicativeHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem scalar_height_eq_log_height_div_degree {K : Type} [Field K] [NumberField K] (a : K) :
    scalarHeight a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have hVecNeZero : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [scalarHeight, formHeight2, h1, projective_height_eq_log_height_div_finrank _ hVecNeZero, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem normalized_log_height_identities : NormalizedHeightIdentities :=
  ⟨fun _ _ _ a => scalar_height_eq_log_height_div_degree a, fun _ _ _ _ x hx => projective_height_eq_log_height_div_finrank x hx⟩

end ArithmeticCore.Roth2.Subspace2
