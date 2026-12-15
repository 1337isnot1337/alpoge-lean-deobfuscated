/- Reading edition
States as a proposition that if a coprime rational function N/M in x with deg N < deg M is
invariant under translation by a point (e,s) with s ≠ 0, then M(e) ≠ 0.
-/

module
public import P.Consequences.V.VeluIsogenyDifferentialIdentities

@[expose] public section

namespace ArithmeticResults

open Polynomial

def TranslationInvariantDenominatorNonzero : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (A B e s : F) (N M : F[X]),
    s ^ 2 = e ^ 3 + A * e + B → s ≠ 0 → IsCoprime N M → N.degree < M.degree →
    (∀ (L : Type) [Field L] [Algebra F L] (x y : L),
        y ^ 2 = x ^ 3 + algebraMap F L A * x + algebraMap F L B →
        (∀ q : F[X], q ≠ 0 → aeval x q ≠ 0) →
        (∀ q : F[X], q ≠ 0 →
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠
            0) →
        aeval x N * aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x -
            algebraMap F L e) M =
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) N *
            aeval x M) →
    M.eval e ≠ 0


end ArithmeticResults
