/- Reading edition
Proves that scaling a lattice and its argument compatibly preserves Fricke values by
cancelling a common twelfth-power factor.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices
import P.Consequences.P.PeriodLatticeRescalingIdentities

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma div_eq_div_of_common_twelfth_power {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem lattice_function_eq_of_homothety (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    latticeFrickeFunction k L' z = latticeFrickeFunction k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := weierstrass_rescaling_identities L L' c hc h
  fin_cases k <;> simp only [latticeFrickeFunction] <;> rw [hg₂, hg₃, hP] <;>
    exact div_eq_div_of_common_twelfth_power hc (by ring) (by ring)

end ArithmeticResults.DegreeTheory
