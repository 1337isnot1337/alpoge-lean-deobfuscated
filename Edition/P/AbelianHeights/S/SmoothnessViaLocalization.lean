/- Reading edition
Defines the submonoid of elements invertible in the larger ring and proves that a
fraction-dominated overring of a smooth local algebra is essentially finite and formally
smooth.
-/

module
public import P.AbelianHeights.F.FractionDominationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings

open NumberField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def invertibleInOverring (B O : Subalgebra (𝓞 L) K) : Submonoid B where
  carrier := {s | (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ O}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using mul_ne_zero ha hb, ?_⟩
    simpa [mul_inv] using O.mul_mem hb' ha'
  one_mem' := ⟨by simp, by simpa using O.one_mem⟩

public theorem smooth_of_fraction_dominated : SmoothOfFractionDominated := by
  intro L K _ _ _ _ B O hB hSubalgHyp hfr
  obtain ⟨-, -, hft, hBSubO⟩ := hB
  letI : Algebra B O := (Subalgebra.inclusion hSubalgHyp).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 L) B O := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsLocalization (invertibleInOverring B O) O := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs0, hInvMem43⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hInvMem43⟩, Subtype.ext (show (s : K) * (s : K)⁻¹ = 1 from
        mul_inv_cancel₀ hs0)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, s, hs, hs0, hInvMem43, rfl⟩ := hfr z hz
      exact ⟨(⟨b, hb⟩, ⟨⟨s, hs⟩, hs0, hInvMem43⟩), Subtype.ext (show b * s⁻¹ * s = b by
        rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one])⟩
    · intro x y h
      exact ⟨1, by rw [Subalgebra.inclusion_injective hSubalgHyp h]⟩
  have h1 : Algebra.EssFiniteType B O := Algebra.EssFiniteType.of_isLocalization (S := O) (invertibleInOverring B O)
  have h2 : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) (invertibleInOverring B O)
  exact ⟨Algebra.EssFiniteType.comp (R := 𝓞 L) (S := B) (T := O),
    Algebra.FormallySmooth.comp (R := 𝓞 L) (A := B) (B := O)⟩

end ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings
