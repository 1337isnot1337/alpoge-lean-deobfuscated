/- Reading edition
Combines differential expansions in regular parameters with the determinant formula for
wedge sums to reduce regular top forms to multiples of a parameter wedge.
-/

module

public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry SmoothProjModel

theorem regular_form_reduction : RegularFormReduction := by
  intro _ hGenerator3 hExistsSigma k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := hGenerator3 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := hExistsSigma k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end ArithmeticCore.V.SchemeSetting2
