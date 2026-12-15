/- Reading edition
Shows that in number fields of fixed degree, ideals containing D have small generators up
to a bounded integer, and residues modulo D have small representatives, with bounds
polynomial in the discriminant.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.M.MinkowskiSmallElementsInNumberFields
set_option autoImplicit false

namespace ProjectiveVarieties2
open NumberField MinkowskiSmallElements

theorem small_ideal_generators_residues : DirectionsIncluded → SmallIdealGeneratorsAndResidues := by
  intro _ r
  refine ⟨4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r, fun K _ _ hr D hD => ?_⟩
  generalize hc : 4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r = c
  have d := one_le_abs_discr3 K
  have q : 0 < 4 ^ r := by positivity
  have h1 := up (a := 4 ^ r) (b := r) (c := c) d (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (up (a := 4) (b := 1) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  have h3 := mul_le_mul_of_nonneg_left (up (a := r * (4 * 2 ^ r) ^ r) (b := r) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  push_cast at h1 h2 h3
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I hD hI
    rw [hr, mul_pow] at e
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans (by linarith)⟩, g⟩
  · obtain ⟨z, h⟩ := exists_approx_by_multiple K hD y
    rw [hr, mul_pow] at h
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (by linarith)⟩

end ProjectiveVarieties2
