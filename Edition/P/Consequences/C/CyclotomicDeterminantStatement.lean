/- Reading edition
Defines the assertion that the determinant of a matrix representing Galois action on
elliptic curve p-torsion gives the action on primitive pth roots of unity.
-/

module
public import P.Consequences.T.TorsionIsogenyAndExplicitPrimeBounds

@[expose] public section

namespace ArithmeticResults

def GaloisDeterminantCyclotomic : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, IsTorsionBasis W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, galoisAction W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end ArithmeticResults
