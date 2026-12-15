/- Reading edition
Characterizes ramification of the prime below a maximal ideal by nontrivial inertia, and
shows a character on the Galois group takes the same value on the chosen Frobenius and any
arithmetic Frobenius.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusAtUnramifiedPrimes

namespace Deduction2

namespace RayNormReciprocity

namespace IntermediateField2

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem isRamifiedPrime_under_iff_inertia_ne_bot (Q : Ideal (𝓞 M)) [Q.IsMaximal] :
    isRamifiedPrime K M (Q.under (𝓞 K)) ↔ Q.inertia Gal(M/K) ≠ ⊥ := by
  constructor
  · rintro ⟨Q', hQPrimeMonic, hPrimeSpec7, hSigmaSpec3⟩
    have : Q'.IsPrime := hQPrimeMonic.isPrime
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q Q'
      hPrimeSpec7.symm
    intro hbot
    apply hSigmaSpec3
    rw [hg, Ideal.inertia_smul, hbot, Subgroup.map_bot]
  · intro h
    exact ⟨Q, inferInstance, rfl, h⟩

theorem character_iterateFrobenius_eq_arithFrob (χ : Gal(M/K) →* ℂˣ) {Q : Ideal (𝓞 M)} [Q.IsMaximal] {τ : Gal(M/K)}
    (hQ : ¬ isRamifiedPrime K M (Q.under (𝓞 K))) (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    χ (arithmeticFrobeniusOrOne K M (Q.under (𝓞 K))) = χ τ := by
  have hI : Q.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hQ ((isRamifiedPrime_under_iff_inertia_ne_bot Q).2 h)
  have hex : ∃ σ : Gal(M/K), ∃ Q' : Ideal (𝓞 M), Q'.IsMaximal ∧
      Q'.under (𝓞 K) = Q.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ Q' :=
    ⟨τ, Q, inferInstance, rfl, hτ⟩
  unfold arithmeticFrobeniusOrOne
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', hQPrimeMonic, hPrimeSpec7, hσ⟩ := hex.choose_spec
  have : Q'.IsPrime := hQPrimeMonic.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q' Q hPrimeSpec7
  have h2 := hσ.conj g
  rw [← hg] at h2
  have hcj : g * hex.choose * g⁻¹ = τ := by
    have hm := h2.mul_inv_mem_inertia hτ
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hm
    exact hm
  rw [← hcj, map_mul, map_mul, map_inv, mul_comm (χ g) (χ _), mul_inv_cancel_right]

end

end IntermediateField2

end RayNormReciprocity

end Deduction2
