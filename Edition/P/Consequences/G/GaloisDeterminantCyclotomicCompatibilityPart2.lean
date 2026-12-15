/- Reading edition
Defines the statement that if a Galois automorphism acts on a p-torsion basis by a matrix
M, then it sends a primitive p-th root of unity ζ to ζ raised to det M.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

def GaloisDetCyclotomicCompatibility : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, IsTorsionBasis W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, galoisAction W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end ArithmeticResults
