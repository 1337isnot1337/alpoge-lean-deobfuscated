/- Reading edition
Extends a prime to a number field extension with a positive vanishing order multiplier
that divides the extension degree in the Galois case.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Module

theorem exists_extension_of_vanishing_order : VanishingOrderExtension := by
  intro F L _ _ _ _ _ v
  obtain ⟨P, hP, hPApply⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP.isPrime, hP0⟩
  have he := Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P v.ne_bot
  have hpos := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P v.ne_bot
  refine ⟨w, v.asIdeal.ramificationIdx' P, Nat.pos_of_ne_zero hpos, fun x => ?_, fun _ => ?_⟩
  · have : w.asIdeal.LiesOver v.asIdeal := hPApply
    simp only [projectiveVanishingOrder, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
    rfl
  · rw [he, ← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P Gal(L/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) Gal(L/F)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end ArithmeticResults
