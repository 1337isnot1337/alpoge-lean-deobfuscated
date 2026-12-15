/- Reading edition
Shows that an element generates a number field over ℚ if its images distinguish all
complex embeddings of the field.
-/

module
public import P.Arithmetic.P.PrimitiveElementAndDiscriminantCriteria

@[expose] public section

namespace ArithmeticCore.UniformDegreeBound2

theorem primitive_of_separates_embeddings : PrimitiveOfSeparatingEmbeddings := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end ArithmeticCore.UniformDegreeBound2
