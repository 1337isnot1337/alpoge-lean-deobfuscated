/- Reading edition
Defines the two partial degrees of a bivariate polynomial, the box of polynomials with
bounded bidegree, the zero locus in the plane, and a curve predicate requiring
irreducibility with both degrees between one and m.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

variable {L : Type} [Field L]

noncomputable def degreeInX (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def yDegree (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | degreeInX G ≤ p ∧ yDegree G ≤ q}

def zeroLocus3 (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def IsAdmissibleCurve (m : ℕ) (SampleDomain : L[X][X]) : Prop :=
  Irreducible SampleDomain ∧ 1 ≤ degreeInX SampleDomain ∧ degreeInX SampleDomain ≤ m ∧ 1 ≤ yDegree SampleDomain ∧ yDegree SampleDomain ≤ m

end TwoEmbeddingInterpolation
