/- Reading edition
Shows that, under the standing hypotheses, module-finiteness of integral closures implies
that derivations preserving a base ring send integral elements to integral elements, by
direct application of a closure lemma.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationsPreserveIntegrality

set_option autoImplicit false

theorem ProjectiveVarieties2.derivation_integral_of_finite_closure : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.UniformBoundInputs → ProjectiveVarieties2.IntegralClosureFinite → ProjectiveVarieties2.DerivationPreservesIntegrality :=
  fun _ _ fn k L _ _ _ _ B _ fg => ProjectiveVarieties2.DerivationIntegrality3.isIntegral_derivation_of_integral B fg (fn k L B fg)
