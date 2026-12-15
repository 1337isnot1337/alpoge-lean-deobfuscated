/- Reading edition
Defines a factorization into a locally monomial boundary factor and a residual ideal whose
support contains no irreducible component of any boundary support.
-/

import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeGeometry

variable {X : Scheme.{u}}

def isLocallyMonomial (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι = ∏ i : Fin E.length, (E.get i).comap U.ι ^ a i

structure BoundaryFactorization (E : List X.IdealSheafData) (I M N : X.IdealSheafData) :
    Prop where
  eq_mul : I = M * N
  supportSubset : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)
  monomial : isLocallyMonomial E M
  minor2 : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
    (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
    ¬ C ⊆ (N.support : Set X)

end SchemeGeometry
