import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraic dependence in a polynomial extension

Project 11, P.M13026, theorem w992386. Original mathematics:
Alpöge–Anonymous–Claude.

A polynomial ring in a finite set of variables has transcendence degree
equal to the cardinality of that set. Adjoining one polynomial variable
raises that degree by one: use the equivalence with multivariate
polynomials indexed by Option σ. Thus a family with two more entries
than σ cannot be algebraically independent.
-/

open MvPolynomial

namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 14–15
def DependenceBound (L A : Type) [Field L] [CommRing A] [Algebra L A] (t : ℕ) : Prop :=
  ∀ v : Fin (t + 1) → A, ¬ AlgebraicIndependent L v

-- Project 11 · P.M90124 · lines 17–18
def PolynomialDependence : Prop :=
  ∀ (L σ : Type) [Field L] [Fintype σ],
    DependenceBound L (Polynomial (MvPolynomial σ L)) (Fintype.card σ + 1)

-- Project 11 · P.M13026 · lines 7–11
theorem polynomial_dependence : PolynomialDependence := by
  intro L σ _ _ v hIndependent
  have h := hIndependent.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end RationalAbcReading.Elimination
