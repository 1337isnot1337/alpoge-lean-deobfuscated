/- Reading edition
Proves bounded implicit derivatives using uniform bound inputs and root extraction in
valuation rings over a field extension.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.H.HomogenizationRootsAndValuations

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties2

theorem local_extension_bound2 : DirectionsIncluded → UniformBoundInputs → HasBoundedImplicitDerivative := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := HomogenizationAndRoots.exists_finite_root_extension k L M s hM
  choose D' hD' using fun i => ((o.latticeInput k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, hvSpec, hle⟩ := u.exists_finite_integrality_test k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), hvSpec, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (DerivationHeights.Frame2.J.map_log_jacobian_det D v) := by
    rw [DerivationHeights.Frame2.J.map_log_jacobian_det, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact HomogenizationAndRoots.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end ProjectiveVarieties2
