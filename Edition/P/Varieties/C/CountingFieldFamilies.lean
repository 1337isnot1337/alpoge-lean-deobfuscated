/- Reading edition
Proves that a family of intermediate fields with uniquely determined twisted automorphisms
is bounded by the number of admissible fields times a power of the automorphism count.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.G.GaloisLiftCompatibilityFiniteness
import P.Varieties.I.IntermediateFieldAutomorphismCounts
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open ProjectiveVarieties2.B

theorem family_count_by_fields : CoreFoundations → FamilyCountByFields := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := AutomorphismCounting.fin hc
  have ex := fun W m => Descent7.ex (h W m).2.1 (h W m).2.2
  exact AutomorphismCounting.finite_of_galois_compatible_lifts (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => Descent7.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => Descent7.exists_algEquiv_trans_of_compatible (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces2.ActsTriviallyOnResidueField O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end ProjectiveVarieties2.C
