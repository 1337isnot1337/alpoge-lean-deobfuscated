/- Reading edition
Proves compatibility of finite theta sums with ring maps and scaling and identifies their
complex values with translated theta functions.
-/

import P.Periods.F.FinitePeriodCertificateTests
import P.Periods.T.ThetaDerivativesAndDivisionHeights

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem map_option_laurent_eval (φ : R →+* S) (ζ : R) (y : BoundedCoordinatePair (Fin g) M → R) :
    φ (int_matrix_ext_of_mod_mul_vec ζ y l u) = int_matrix_ext_of_mod_mul_vec (φ ζ) (φ ∘ y) l u := by
  simp only [int_matrix_ext_of_mod_mul_vec, map_sum, map_mul, map_pow, Function.comp_apply]

theorem support_weight_smul (ζ c : R) (y : BoundedCoordinatePair (Fin g) M → R) :
    int_matrix_ext_of_mod_mul_vec ζ (c • y) l u = c * int_matrix_ext_of_mod_mul_vec ζ y l u := by
  simp only [int_matrix_ext_of_mod_mul_vec, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem theta_sum_eq_translate_at_torsion (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω) :
    int_matrix_ext_of_mod_mul_vec (expPiI (1 / M ^ 2)) (thetaNullValue M Ω) l u = twisted_translate 1 (torsion_of_smooth_case M u) (theta7 Ω)
      (torsion_of_smooth_case M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := exists_residue_translation (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_of_smooth_case M l + torsion_of_smooth_case M u = boundedToRealPair r + integerToRealPair q := by
    rw [torsion_of_smooth_case, torsion_of_smooth_case, ← smul_add, ← lattice_cast_add, hq, lattice_cast_add,
      lattice_cast_zsmul, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← torsion_point_eq_inv_smul_lattice]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : BoundedCoordinatePair (Fin g) M => CompatibleOrder M (l + u) (integerRepresentatives r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : expPiI (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = expPiI (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← expPiI_intCast_mul,
      Int.emod_def]
    refine exp_pi_i_eq_of_add_two_int (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [int_matrix_ext_of_mod_mul_vec, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [twisted_translate, e, theta_add_integral_pair h, ← exp_pi_i_int, ← exp_pi_i_add,
    ← mul_assoc, ← exp_pi_i_add, thetaNullValue]
  congr 2
  rw [torsion_point_eq_inv_smul_lattice r, torsion_of_smooth_case, torsion_of_smooth_case, symplectic_smul_left,
    symplectic_smul_right, symplectic_smul_right, symplectic_lattice_pair,
    symplectic_lattice_pair,
    dotProduct_comm q.1 (integerRepresentatives r).2, dotProduct_comm q.2 (integerRepresentatives r).1]
  push_cast
  field_simp
  ring

end PeriodLatticeRealization.PeriodEncodingEnumeration
