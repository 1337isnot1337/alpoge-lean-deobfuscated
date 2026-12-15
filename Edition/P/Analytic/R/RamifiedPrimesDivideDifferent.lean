/- Reading edition
Shows the set of ramified primes is finite and the extension of their product divides the
square of the different ideal, since ramified primes have index at least two.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.ChebotarevCharacterMoments

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

attribute [local instance] FractionRing.liftAlgebra

private lemma ramificationIdx_ge_two_of_ramified (v : HeightOneSpectrum (𝓞 K)) (hWitness : v ∈ fullyRamifiedPrimes K L)
    (Q : Ideal (𝓞 L)) (hQMaximal2 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) :
    2 ≤ Q.ramificationIdx (𝓞 K) := by
  have hI : Q.inertia Gal(L/K) ≠ ⊥ := hWitness Q hQMaximal2 hQ
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  have h1 : 1 < Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hI
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q Gal(L/K)] at h1
  omega

omit [IsGalois K L] in
private lemma ramification_power_dvd_different (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    (hQ : Q ∈ v.asIdeal.primesOver (𝓞 L)) :
    Q ^ (Q.ramificationIdx (𝓞 K) - 1) ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  have hdvd : Q ^ Q.ramificationIdx (𝓞 K) ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hQ)
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) Q _ v.ne_bot hdvd

theorem ramified_primes_finite : (fullyRamifiedPrimes K L).Finite := by
  have hD : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hD' : (differentIdeal (𝓞 K) (𝓞 L)).under (𝓞 K) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    exact Ideal.under_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  refine (Ideal.finite_factors hD').subset ?_
  intro v hWitness
  have hKerLe : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 L))).mp
      (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQMaximal2, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal hKerLe
  have h2 := ramificationIdx_ge_two_of_ramified v hWitness Q hQMaximal2 hQ
  have hmem : Q ∈ v.asIdeal.primesOver (𝓞 L) := ⟨hQMaximal2.isPrime, ⟨hQ.symm⟩⟩
  have h := ramification_power_dvd_different v Q hmem
  have hQDvdDiff : Q ∣ differentIdeal (𝓞 K) (𝓞 L) := (dvd_pow_self Q (by omega)).trans h
  change v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le] at hQDvdDiff ⊢
  rw [← hQ]
  exact Ideal.comap_mono hQDvdDiff

theorem ramified_product_dvd_different_sq :
    (∏ v ∈ (ramified_primes_finite (K := K) (L := L)).toFinset, v.asIdeal).map
        (algebraMap (𝓞 K) (𝓞 L)) ∣ differentIdeal (𝓞 K) (𝓞 L) ^ 2 := by
  classical
  rw [show ∀ I : Ideal (𝓞 K), I.map (algebraMap (𝓞 K) (𝓞 L)) =
      Ideal.mapHom (algebraMap (𝓞 K) (𝓞 L)) I from fun _ => rfl, map_prod]
  simp only [Ideal.mapHom_apply]
  apply Finset.prod_dvd_of_coprime
  · intro v _ w _ hvw
    simp only [Function.onFun]
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
      v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)), Ideal.map_top]
  · intro v hWitness
    rw [Set.Finite.mem_toFinset] at hWitness
    have hv' : v.asIdeal.IsMaximal := v.isMaximal
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) v.ne_bot]
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      simp only [Function.onFun]
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      have hQ' : Q ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hQ
      apply IsCoprime.pow
      rw [Ideal.isCoprime_iff_sup_eq]
      exact (Ideal.isMaximal_of_mem_primesOver hP').coprime_of_ne
        (Ideal.isMaximal_of_mem_primesOver hQ') hPQ
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      have hPMax : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP'
      have h2 := ramificationIdx_ge_two_of_ramified v hWitness P hPMax hP'.2.over.symm
      have h := ramification_power_dvd_different v P hP'
      calc P ^ P.ramificationIdx (𝓞 K) ∣ P ^ ((P.ramificationIdx (𝓞 K) - 1) * 2) :=
            pow_dvd_pow _ (by omega)
        _ = (P ^ (P.ramificationIdx (𝓞 K) - 1)) ^ 2 := pow_mul _ _ _
        _ ∣ _ := pow_dvd_pow_of_dvd h 2

end

end Chebotarev
end Deduction2
