/- Reading edition
Expresses ℘(z − t) − ℘(t) using the lattice invariants, both derivatives and inverse
powers of ℘(z) − ℘(t) when the values differ.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices
import P.Consequences.W.WeierstrassPAdditionByConstancy
import P.Consequences.W.WeierstrassPSecondDerivative
import P.Consequences.W.WeierstrassPrincipalPartLimits
import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem weierstrass_p_sub_difference_formula (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (hNonzero : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have hAux := weierstrassP_add_of_fiber_deriv_pole weierstrassP_surjective_and_fibers weierstrassP_derivative_identities
    weierstrass_pole_limits L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at hAux
  rw [hAux, weierstrassSecantSlope, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr hNonzero
  have hz2 := L.derivWeierstrassP_sq z hz
  have hDerivSq := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + hDerivSq)

end ArithmeticResults.DegreeTheory
