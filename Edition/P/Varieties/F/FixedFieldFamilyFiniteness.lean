/- Reading edition
Proves that a family of finitely generated subfields whose fixing automorphisms are
determined by inertia data at integral places must be finite, using a bounded counting
import.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.G.GaloisLiftCompatibilityFiniteness

set_option autoImplicit false

namespace ProjectiveVarieties2.B
theorem fixed_field_family_finite_of_imports : ImportedFoundations → FinitelyManyDescentFields := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 hBound f _ h u
  obtain ⟨M, _, hM⟩ := hBound Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact Descent7.finite_of_galois_compatible_lifts (fun W m => Descent7.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces2.ActsTriviallyOnResidueField O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end ProjectiveVarieties2.B
