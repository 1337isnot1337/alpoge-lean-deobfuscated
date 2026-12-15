/- Reading edition
Proves that the Frobenius share of a Galois automorphism at a natural number is invariant
under conjugation by any element of the Galois group via a bijection on primes above the
prime.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors.CharacterMap

open NumberField IsDedekindDomain
open scoped Pointwise

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem frobeniusShare_conj (c τ : Gal(M/ℚ)) (p : ℕ) :
    ZeroEstimates.frobeniusShare M (τ * c * τ⁻¹) p = ZeroEstimates.frobeniusShare M c p := by
  unfold ZeroEstimates.frobeniusShare
  split_ifs with h
  · congr 1
    refine congrArg Nat.cast (Nat.card_congr ?_)
    exact
      { toFun := fun P => ⟨τ⁻¹ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩, by
            have hc := P.2.2.conj τ⁻¹
            have e : τ⁻¹ * (τ * c * τ⁻¹) * τ⁻¹⁻¹ = c := by group
            rw [e] at hc
            exact hc⟩
        invFun := fun P => ⟨τ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩,
          P.2.2.conj τ⟩
        left_inv := fun P => Subtype.ext (smul_inv_smul τ P.1)
        right_inv := fun P => Subtype.ext (inv_smul_smul τ P.1) }
  · rfl

end ZetaTheory.LocalFactors.CharacterMap
