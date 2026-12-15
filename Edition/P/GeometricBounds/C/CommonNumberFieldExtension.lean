/- Reading edition
States that any two number fields extending a common base field embed compatibly into a
single larger number field forming scalar towers.
-/

import Mathlib

noncomputable section

open NumberField
open scoped TensorProduct

namespace ArithmeticCore.MilnorWood2.Approximation3.CommonExtension

theorem exists_common_numberField_extension2 (F E E' : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Field E'] [NumberField E'] [Algebra F E'] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : Algebra E L) (_ : Algebra E' L), IsScalarTower F E L ∧ IsScalarTower F E' L := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (E ⊗[F] E')
  let _ : Field (E ⊗[F] E' ⧸ M) := Ideal.Quotient.field M
  let mul_mul_inv_mul_cancel : Algebra E' (E ⊗[F] E' ⧸ M) :=
    ((Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight : E' →ₐ[F] E ⊗[F] E').toRingHom).toAlgebra
  have hScalarTower4 : IsScalarTower F E' (E ⊗[F] E' ⧸ M) := IsScalarTower.of_algebraMap_eq fun x => by
    show Ideal.Quotient.mk M (algebraMap F (E ⊗[F] E') x) =
      Ideal.Quotient.mk M (Algebra.TensorProduct.includeRight (algebraMap F E' x))
    rw [AlgHom.commutes]
  have : CharZero (E ⊗[F] E' ⧸ M) := charZero_of_injective_algebraMap (algebraMap F (E ⊗[F] E' ⧸ M)).injective
  have : Module.Finite F (E ⊗[F] E' ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F M).toLinearMap (Ideal.Quotient.mkₐ_surjective F M)
  have hfin : Module.Finite ℚ (E ⊗[F] E' ⧸ M) := Module.Finite.trans F _
  have binaryEquiv : NumberField (E ⊗[F] E' ⧸ M) := @NumberField.mk _ _ ‹_› (by convert hfin; exact Subsingleton.elim _ _)
  exact ⟨E ⊗[F] E' ⧸ M, inferInstance, binaryEquiv, inferInstance, inferInstance, mul_mul_inv_mul_cancel, inferInstance, hScalarTower4⟩

end ArithmeticCore.MilnorWood2.Approximation3.CommonExtension
