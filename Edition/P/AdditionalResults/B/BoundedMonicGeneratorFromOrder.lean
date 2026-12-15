/- Reading edition
Combines direction inclusion, arithmetic computability, a local homogeneous polynomial
condition and the order hypothesis to obtain a bounded monic generator.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.M.ModelIdealReductionAtUniformizer
import P.Varieties.F.FlatPrimeReductionCanonical

set_option autoImplicit false

theorem ProjectiveVarieties2.W.consequence_of_directions_and_order : ProjectiveVarieties2.DirectionsIncluded → SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → ProjectiveVarieties2.LocalChartUnitExists → ProjectiveVarieties2.W.Order → ProjectiveVarieties2.W.CanonicalOfCompleteIntersection := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h scaleChain e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact FiniteGaloisRestriction.exists_canonical_comap_valuationSubring o.sat o.gen o.cramer o.hEvaluationTransfer o.closure O m (ModelReduction.isPrime_saturated_of_isModel o.sat m) rfl ir p f p' r G h scaleChain e
