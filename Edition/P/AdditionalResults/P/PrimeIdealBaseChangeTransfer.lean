/- Reading edition
Uses a common extension field to transfer primality of a polynomial ideal from an
algebraically closed extension to an arbitrary field extension.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.P.PrimeIdealsUnderFieldBaseChange

set_option autoImplicit false

theorem ProjectiveVarieties2.F.prime_map_of_prime_alg_closed_map : ProjectiveVarieties2.F.GoodReductionInputs → ProjectiveVarieties2.F.PrimeStableUnderBaseChange := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, psiZero, ψ₁, e⟩ := BaseChangePrimes.exists_common_field_extension2 φ₀ φ₁
  have p := BaseChangePrimes.up psiZero h
  rw [BaseChangePrimes.ideal_map_map_comp2, e, ← BaseChangePrimes.ideal_map_map_comp2] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
