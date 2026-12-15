/- Reading edition
Shows that the monic defining polynomial of a plane model is irreducible when its degree
equals the extension degree over the first coordinate field.
-/

module
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem IsPlaneModel.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : IsPlaneModel x y G) : Irreducible G := by
  have := h.finite_dimensional
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.minpoly_eq_map_aeval] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end ArithmeticCore.FrobeniusProjectiveFiltration
