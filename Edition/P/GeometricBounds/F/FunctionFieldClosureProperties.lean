/- Reading edition
Combines the principal-ideal, Frobenius integral-closure finiteness, and pole-bounded
space results to assemble the integral closure package for function fields over perfect
fields.
-/

import P.GeometricBounds.F.FrobeniusIntegralClosureFiniteness
import P.GeometricBounds.P.PoleBoundedSpaceMembership

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace ArithmeticCore.MilnorWood2.Field

theorem integral_closure_properties : IntegralClosureProperties := by
  intro k K _ _ _ _ φ hφ hfin
  have := is_principal_ideal_ring_adjoin_singleton hφ
  have hR := finite_integralClosure_adjoin hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, mem_pole_bounded_space_iff φ, fun f hf => eventually_mem_poleBoundedSpace ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end ArithmeticCore.MilnorWood2.Field
