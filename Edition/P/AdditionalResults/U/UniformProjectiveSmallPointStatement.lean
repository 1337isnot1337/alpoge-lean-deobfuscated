/- Reading edition
Defines a uniform bound on the number of projective points of sufficiently small canonical
height for fixed dimension, map degree, and number field degree bound.
-/

import P.AdditionalResults.P.ProjectiveEndomorphismStatements
set_option autoImplicit false

namespace IntegralBasis

def Small2 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.canonicalHeight8 x.rep ≤ 1}.encard ≤ B

end IntegralBasis
