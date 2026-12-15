/- Reading edition
Defines maximal absolute coefficient for univariate and multivariate integer polynomials,
an iterated square-growth bound, factor and resultant height bounds, and the Kronecker
substitution homomorphism into ℤ[X].
-/

module
public import Mathlib

@[expose] public section

open Polynomial

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2

def maxCoeffNatAbs (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def mvMaxCoeffNatAbs {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def iteratedSquareBound : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (iteratedSquareBound S ((N + 1) * N))

def factorCoeffBound (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def resultantBound2 (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def radixSubstitution (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end ArithmeticCore.UniformSelection.ExplicitInequalities2
