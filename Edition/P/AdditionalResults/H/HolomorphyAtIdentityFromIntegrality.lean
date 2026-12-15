/- Reading edition
Combines integrality of derivations, finite integral closures and valuation-ring existence
for smooth subalgebras to establish holomorphy at the identity, under the standing
structural hypotheses.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationsPreserveIntegrality

set_option autoImplicit false

theorem ProjectiveVarieties2.holomorphic_at_identity_of_integrality : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.UniformBoundInputs → ProjectiveVarieties2.DvrIntersectionCriterion → ProjectiveVarieties2.IntegralClosureFinite → ProjectiveVarieties2.DerivationPreservesIntegrality → ProjectiveVarieties2.DerivationTagIntegrality := by
  intro _ _ ha fn hFinGen k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine ProjectiveVarieties2.DerivationIntegrality3.holomorphic B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O hOInt h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨hOInt, (ProjectiveVarieties2.DerivationIntegrality3.derivation_mem_valuationSubring B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : DerivationHeights.Frame2.J.map_log_jacobian_det D u ∈ O := by
    rw [DerivationHeights.Frame2.J.map_log_jacobian_det, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ProjectiveVarieties2.DerivationIntegrality3.derivation_mem_valuationSubring B (D (τ i)) (hFinGen k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))
