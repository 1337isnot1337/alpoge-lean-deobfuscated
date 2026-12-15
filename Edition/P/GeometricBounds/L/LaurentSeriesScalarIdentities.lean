/- Reading edition
Identifies scalar multiplication with multiplication by a constant Laurent series and
proves compatibility with subalgebra membership and algebra automorphisms.
-/

import P.GeometricBounds.S.SaturatedLaurentFiltrations

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2

variable {R : Type} [CommRing R]

theorem algebraMap_eq_single_zero (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem smul_eq_algebraMap_mul (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [algebraMap_eq_single_zero, HahnSeries.single_zero_mul_eq_smul]

theorem smul_mem_laurent_subalgebra (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [smul_eq_algebraMap_mul]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem algEquiv_smul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, map_mul, AlgEquiv.commutes]

end ArithmeticCore.MilnorWood2.Genus2
