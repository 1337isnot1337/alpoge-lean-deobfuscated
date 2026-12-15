/- Reading edition
Derives integral closure and point criteria from the series hypotheses using finiteness of
quotients by nonzero principal ideals in standard filtration rings.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.I.IntegralClosureViaPointKernels
import P.GeometricBounds.P.PrincipalQuotientsOfFiltrationRings
import P.GeometricBounds.F.FormalSmoothnessOfFiltrationBaseChange
import P.GeometricBounds.C.CotangentGenerationFromLinearGrowth

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open Expansion2.IntegralClosureAndPointCriteria.PointKernelCriteria Expansion2.IntegralClosureAndPointCriteria.FiltrationRingQuotients Expansion2.IntegralClosureAndPointCriteria.FiltrationBaseChange
open Expansion2.IntegralClosureAndPointCriteria.CotangentGrowth

theorem integral_closure_criteria_from_series : IntegralClosureCriteriaFromSeries := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : SaturatedFiltration L g), C.IsStandard → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (finite_quotient_and_finrank_le_pole_order s.hMinimalVectors C hC x hx).1
  have hAlgClosed : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : SaturatedFiltration L g), C.IsStandard →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := filtration_ring_noetherian s.hReduce C hC
    exact integrally_closed_iff_ker_cyclic_mod_sq (hfin L C hC) (filtration_ring_not_field s.hMinimalVectors C hC)
  refine ⟨fun L _ _ C hC => ⟨hAlgClosed L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := filtration_ring_noetherian s.hReduce C hC
    exact point_ker_not_le_sq (filtration_ring_not_field s.hMinimalVectors C hC) χ
  · obtain ⟨h1, h2⟩ := finite_quotient_and_finrank_le_pole_order s.hMinimalVectors C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact encard_vanishing_characters_le y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).IsStandard := ((s.hReduce R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := formally_smooth_filtration_map C hC ρ
    refine (hAlgClosed L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := exists_ker_elem_order_twice_genus_add_one s.hReduce (C.map ρ) hC' χ
    refine ker_cyclic_mod_sq_of_linear_growth χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := finite_quotient_and_finrank_le_pole_order s.hMinimalVectors (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have hOrderPow : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [hOrderPow, hxo, h3, Int.toNat_natCast]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
