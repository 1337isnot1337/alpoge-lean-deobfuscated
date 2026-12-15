/- Reading edition
Adjoins a finite set whose pointwise stabilizer is the representation kernel to obtain a
finite Galois extension of degree equal to the image cardinality.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open Module

private theorem fixes_adjoin_of_fixes_set {F E : Type} [Field F] [Field E] [Algebra F E] {S : Set E}
    {σ : E ≃ₐ[F] E} (h : ∀ x ∈ S, σ x = x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem exists_galois_extension_of_kernel : FiniteSetKernelGaloisExtension := by
  intro F _ _ G _ r S hS hr
  have : Finite S := hS
  have hFixingEq : (IntermediateField.adjoin F S).fixingSubgroup = r.ker := by
    ext σ
    rw [MonoidHom.mem_ker, hr, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin F S hx), fixes_adjoin_of_fixes_set⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, ?_, ?_, hFixingEq⟩
  · rw [← InfiniteGalois.normal_iff_isGalois, hFixingEq]
    infer_instance
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hFixingEq, Subgroup.index_ker]

end ArithmeticResults
