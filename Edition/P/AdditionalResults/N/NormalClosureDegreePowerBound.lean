/- Reading edition
Bounds the degree of the normal closure of a number field of degree d inside the algebraic
numbers by d raised to d.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic.ArithmeticAuxiliaries

open NumberField Module IntermediateField

theorem finrank_normal_closure_le_self_pow (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k AlgNumbers) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] AlgNumbers),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : ComplexSubfield) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] AlgNumbers)), f.fieldRange : ComplexSubfield) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k AlgNumbers = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] AlgNumbers)), f.fieldRange by
    simp [normalClosure_def]]

end AbelianVarietyArithmetic.ArithmeticAuxiliaries
