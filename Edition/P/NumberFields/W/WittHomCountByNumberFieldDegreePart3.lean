/- Reading edition
Bounds the cardinality of any finite set of ring homomorphisms from a number field’s ring
of integers into Witt vectors by the field degree.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart3

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem card_witt_homs_le_degree (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* ResidueClosureWittVectors P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* ResidueClosureWittVectors P) ≃ (𝓞 𝔽 →ₐ[ℤ] ResidueClosureWittVectors P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* ResidueClosureWittVectors P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* ResidueClosureWittVectors P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] ResidueClosureWittVectors P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (ResidueClosureWittVectors P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end ArithmeticCore.NumberFields
