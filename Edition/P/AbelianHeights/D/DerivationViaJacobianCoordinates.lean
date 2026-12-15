/- Reading edition
Proves that a derivation acting as the Jacobian on frame coordinates acts on every chart
element through the corresponding Jacobian coordinate parts.
-/

module
public import P.AbelianHeights.M.MinorRatioStatements

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists

open LogChartPatching

public theorem derivation_jacobian_formula_holds : DerivationJacobianFormula := by
  intro R K _ _ _ g F B _ _ _ _ π f i d hDerivProp hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.polynomialJacobianCoords f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ hDerivProp (key.trans (mul_comm _ _))

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists
