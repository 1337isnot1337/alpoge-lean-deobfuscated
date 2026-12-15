/- Reading edition
Shows that lower coefficients determine a monic rational polynomial of fixed degree and
bounds its number of distinct complex roots by its degree.
-/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

section

noncomputable section

namespace ArithBounds.CountingFieldsBounds2.PolynomialCounting
open Polynomial

theorem monic_eq_of_coeff_eq_below_degree {p q : ℚ[X]} (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = q.natDegree)
    (h : ∀ i < p.natDegree, p.coeff i = q.coeff i) : p = q := by
  ext i
  rcases lt_trichotomy i p.natDegree with hi | rfl | hi
  · exact h i hi
  · rw [hp.coeff_natDegree, hd, hq.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt (hd ▸ hi)]

theorem card_complex_aroots_le_natDegree (p : ℚ[X]) : (p.aroots ℂ).toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

end ArithBounds.CountingFieldsBounds2.PolynomialCounting

end

end
