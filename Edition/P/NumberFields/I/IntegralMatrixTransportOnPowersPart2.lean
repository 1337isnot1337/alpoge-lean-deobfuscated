/- Reading edition
Defines the transport of integral matrix actions through a power equivalence, showing it
extends integer maps, composes multiplicatively, distributes over joins, and dominates the
Frobenius lift of mapped subobjects.
-/

import P.NumberFields.F.FrobeniusLiftOnExtendedSubobjectsPart2

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace TensorIdentityEquivalence
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed2} (h : TensorIdentityEquivalence T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def integralMatrixOp (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (restrictScalarsMatrix ω t))

theorem integralMatrixOp_intCast (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.integralMatrixOp ω (intMatrixCast (𝓞 𝔽) t) X = X.map t := by
  have hc : intMatrixCast ℤ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) = matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [integralMatrixOp, restrict_scalars_int_matrix_cast, hc, ← h.map, OrderIso.symm_apply_apply]

theorem integralMatrixOp_mul (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.integralMatrixOp ω (t * s) X = h.integralMatrixOp ω t (h.integralMatrixOp ω s X) := by
  rw [integralMatrixOp, integralMatrixOp, integralMatrixOp, OrderIso.apply_symm_apply, SubmoduleModel.Sub.map_map2, blockLeftMul_mul]

theorem integralMatrixOp_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.integralMatrixOp ω t (X ⊔ X') = h.integralMatrixOp ω t X ⊔ h.integralMatrixOp ω t X' := by
  rw [integralMatrixOp, integralMatrixOp, integralMatrixOp, (h.e ι).map_sup, SubmoduleModel.Sub.map_sup2, (h.e κ).symm.map_sup]

theorem integralMatrixOp_add_le (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.integralMatrixOp ω (t + t') X ≤ h.integralMatrixOp ω t X ⊔ h.integralMatrixOp ω t' X := by
  rw [integralMatrixOp, integralMatrixOp, integralMatrixOp, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, blockLeftMul_add]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arithmeticAction_add_apply]
  exact add_mem (SubmoduleModel.Sub.le_iff_pointwise.1 le_sup_left (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩))
    (SubmoduleModel.Sub.le_iff_pointwise.1 le_sup_right (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩))

end TensorIdentityEquivalence

namespace EquivariantScalarExtension
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : TensorIdentityEquivalence (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integralMatrixOp_restrict_le (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.integralMatrixOp ω t (E.restrictScalarsSub ℓ h ι S) ≤ E.restrictScalarsSub ℓ h κ (S.map (toFieldMatrix t)) := by
  change (h.e κ).symm ((h.e ι (E.restrictScalarsSub ℓ h ι S)).map (restrictScalarsMatrix ω t)) ≤
    (h.e κ).symm (A.placeImage ℓ (E.st.e κ (S.map (toFieldMatrix t))))
  rw [transport_restrictScalarsSub, (h.e κ).symm.le_iff_le, E.st.map, restrict_scalars_matrix_to_field E.b_eq]
  exact A.map_frobenius_lift2 ℓ _ _

end EquivariantScalarExtension
end ArithmeticCore.NumberFields
