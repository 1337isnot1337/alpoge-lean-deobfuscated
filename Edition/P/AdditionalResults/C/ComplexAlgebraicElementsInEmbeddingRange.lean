/- Reading edition
Shows that every complex number algebraic over ℚ lies in the image of any embedding of the
algebraic numbers into ℂ.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace Transcendence.K

open Complex ComplexConjugate
open AbelianVarietyArithmetic

theorem exists_preimage_of_algebraic (e : AlgNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral AlgNumbers x := (h.tower_top AlgNumbers).isIntegral
  exact minpoly.mem_range_of_degree_eq_one AlgNumbers x
    (IsAlgClosed.degree_eq_one_of_irreducible AlgNumbers (minpoly.irreducible h1))

end Transcendence.K
