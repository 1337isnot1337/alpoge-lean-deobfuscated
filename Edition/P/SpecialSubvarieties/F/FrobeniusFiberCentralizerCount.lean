/- Reading edition
Shows that the number of unramified primes of L above v with Frobenius σ, multiplied by
the order of σ, equals the size of the centralizer of σ.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.F.FrobeniusAtUnramifiedPrimes

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem card_frobenius_primes_mul_orderOf (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (hWitness : v ∈ frobeniusPrimes σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨primeIdeal, hIdealSpec, hIdealAux, hPrimeAux9, hPrimeCondition2⟩ := hWitness
  have : primeIdeal.IsPrime := hIdealSpec.isPrime
  have hIdealNeBot : primeIdeal ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← hIdealAux, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have hConjugateNeBot : ∀ g : Gal(L/K), g • primeIdeal ≠ ⊥ := by
    intro g h
    apply hIdealNeBot
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have hZpowersLeCentralizer : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) primeIdeal := by
    ext I
    constructor
    · rintro ⟨Q, ⟨hQPrime, hQUnder, hQAux⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        primeIdeal Q.asIdeal (by rw [hIdealAux, hQPrime])
      have h1 := hPrimeCondition2.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := frobenius_unique_of_unramified hQUnder h1 hQAux
      have hCentral3 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, hCentral3⟩, hg.symm⟩
    · rintro ⟨⟨g, hCentral3⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp hCentral3, mul_inv_cancel_right]
      refine ⟨⟨g • primeIdeal, inferInstance, hConjugateNeBot g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • primeIdeal).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact hIdealAux
      · change (g • primeIdeal).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, hPrimeAux9, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • primeIdeal)
        have h3 := hPrimeCondition2.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) primeIdeal =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← stabilizer_eq_zpowers_frobenius hPrimeAux9 hPrimeCondition2, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZpowersLeCentralizer).toEquiv, Subgroup.index_mul_card]

end

end Chebotarev
end Deduction2
