/- Reading edition
Proves that the projective logarithmic height of the pair (1, x) equals the affine
logarithmic height of x over any number field by rewriting via coordinate swap invariance.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

section

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

theorem log_height_one_pair_eq_affine : LogHeightOnePairEqAffine := by
  intro F _ _ x
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap]

end

end ArithmeticCore.V.SchemeSetting2
