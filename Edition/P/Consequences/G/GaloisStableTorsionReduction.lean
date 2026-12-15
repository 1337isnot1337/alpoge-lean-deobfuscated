/- Reading edition
Uses the Galois structure of an algebraic closure to derive a conditional result for a
Weierstrass curve and a torsion point satisfying a stability hypothesis.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

theorem torsion_reduction_of_galois_stability : GeneratorInvarianceImpliesDescent := by
  classical
  intro hStatement hAux F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T) =
        normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have hOrderEq : addOrderOf (galoisAction W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (hStatement F _ _ W σ.toAlgHom p T).symm.trans (hAux _ _ p _ _ hp hT hOrderEq (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end ArithmeticResults
