/- Reading edition
Proves smoothness of a normal standard filtration from a cell decomposition and
discriminant hypothesis using coprimality of adjacent genus-scaled indices.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PerturbedPoleGenerators
import P.GeometricBounds.C.ConductorDerivativeMembership
import P.GeometricBounds.J.JacobianChartSmoothness
import P.GeometricBounds.P.PerturbedPoleJacobianSpan

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2 Genus2.LaurentFiltrations PerturbedPoleGenerators Expansion2.SmoothnessOfNormalFiltration

theorem smoothness_of_normal_filtration : FiltrationSmoothnessFromCells := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd D t) (perturbedPoleEven D u) F := fun t u =>
    (hC.order_zero_constant_coeff.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (perturbedPoleOdd_isMonicPole hD t)
      (perturbedPoleEven_isMonicPole hD u)).2.2.2 g D inferInstance hD (perturbedPoleOdd_mem_ring t) (perturbedPoleEven_mem_ring u)
  choose F hF using hrel
  have hSmooth := PerturbedPoleJacobianSpan.span_range_aeval_pderiv_eq_top hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ hSmooth ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have hApplied := SmoothnessProof.smooth_localization_away_jacobian hC.order_zero_constant_coeff (by omega) (by omega) hcop (perturbedPoleOdd_mem_ring l.1) (perturbedPoleEven_mem_ring l.2)
    (perturbedPoleOdd_isMonicPole hD l.1) (perturbedPoleEven_isMonicPole hD l.2) (hF l.1 l.2) fun x hx =>
      ConductorDerivativeMembership.aeval_pderiv_mul_mem_adjoin hC.order_zero_constant_coeff hD (by omega) (by omega) hcop (perturbedPoleOdd_mem_ring l.1) (perturbedPoleEven_mem_ring l.2)
        (perturbedPoleOdd_isMonicPole hD l.1) (perturbedPoleEven_isMonicPole hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact hApplied

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
