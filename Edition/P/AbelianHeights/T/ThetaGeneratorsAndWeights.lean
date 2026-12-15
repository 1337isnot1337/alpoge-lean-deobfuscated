/- Reading edition
Defines the family of theta-function generators in the function field, indexed by the root
of unity, theta constants, frame determinants and Jacobians, together with their weights
and the generated algebra and field.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}
def thetaGenerator2 (g M : ℕ) : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) → FunctionField3 g :=
  fun o => algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
    (o.elim (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) (Sum.elim (thetaGenerator M) (Sum.elim (frameJacobianForm M) (scaledGradientDet M))))

def extendedFrameWeight (g M : ℕ) : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => thetaFrameExponent g) fun _ => g + 2))

abbrev thetaGeneratorAlgebra2 (g M : ℕ) : Subalgebra ℚ (FunctionField3 g) := Algebra.adjoin ℚ (Set.range (thetaGenerator2 g M))

abbrev thetaGeneratorField (g M : ℕ) : Subfield (FunctionField3 g) := Subfield.closure (Set.range (thetaGenerator2 g M))

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
