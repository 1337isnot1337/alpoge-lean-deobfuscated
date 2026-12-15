/- Reading edition
Combines the finite place existence bound with a block embedding to establish the
existence of independent sites of controlled length.
-/

module

public import P.Zeta.F.FinitePlaceWithControlledResidueCount

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_independent_sites : ExistsIndependentSites L := by
  obtain ⟨c₀, hc₀, hS⟩ := exists_finite_place_with_bounds (L := L)
  refine ⟨c₀, hc₀, fun h hExt m0 hL => ⟨permutingSymmetry h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' hwAux hpr hn hE hι hR hB hAE hRhoAux hOLe hcLarge
  obtain ⟨U, hlen, hb⟩ := hS h hExt m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' hwAux hpr hn hE hι hR hB hAE hRhoAux
    hOLe hcLarge
  have hRhoPos : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ hRhoPos]
    nlinarith
  exact ⟨U.s.toReductionData7, hlen, U.linear_independent_of_cover (by linarith) hn (ho'.trans hinv) hb⟩

end ZetaTheory.ScalarExtensionEquiv
