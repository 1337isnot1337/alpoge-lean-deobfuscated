/- Reading edition
Proves that intermediate fields of bounded degree whose elements are integral away from a
fixed integer number at most a polynomial in that integer times the discriminant.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.B.BoundedRamificationFieldFiniteness
set_option autoImplicit false

namespace ProjectiveVarieties2.C

theorem bounded_ramification_field_count : CoreFoundations → BoundedRamificationFieldCount := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.addClosure id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.addClosure _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.addClosure _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.addClosure _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => BoundedDiscriminantFields.finite_bounded_discriminant_fields o.traceDual o.hull l p⟩
end ProjectiveVarieties2.C
