/- Reading edition
Bounds the prime-ideal zeta sum over degree-one primes of an extension by the degree times
the sum over base primes coprime to a modulus that are norms, plus a constant.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormPrimeSets
import P.Analytic.P.PrimeIdealZetaSumMonotonicity

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private noncomputable def underPrime (K : Type) [Field K] [NumberField K] {M : Type} [Field M]
    [NumberField M] [Algebra K M] (P : IsDedekindDomain.HeightOneSpectrum (𝓞 M)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨P.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) P.ne_bot⟩

omit [IsGalois K M] in
private lemma relNorm_eq_under_of_prime_norm (P : IsDedekindDomain.HeightOneSpectrum (𝓞 M))
    (hP : (Ideal.absNorm P.asIdeal).Prime) :
    Ideal.relNorm (𝓞 K) P.asIdeal = P.asIdeal.under (𝓞 K) ∧
      Ideal.absNorm (P.asIdeal.under (𝓞 K)) = Ideal.absNorm P.asIdeal := by
  have : P.asIdeal.IsMaximal := P.isMaximal
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal (P.asIdeal.under (𝓞 K))
  have h2 := Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 M) (I := P.asIdeal)
  rw [h1, map_pow] at h2
  rw [← h2] at hP
  have hf := Nat.Prime.eq_one_of_pow hP
  rw [hf, pow_one] at h1 h2
  exact ⟨h1, h2⟩

omit [NumberField K] in
private lemma le_of_not_isCoprime (p n : Ideal (𝓞 K)) (hp : p.IsMaximal) (h : ¬ IsCoprime p n) :
    n ≤ p := by
  rw [Ideal.isCoprime_iff_sup_eq] at h
  have := hp.eq_of_le h le_sup_left
  calc n ≤ p ⊔ n := le_sup_right
    _ = p := this.symm

omit [IsGalois K M] in
private lemma prime_norm_zeta_sum_le_split (m : Ideal (𝓞 K)) (s : ℝ) (hs : 1 < s) :
    ({P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | (Ideal.absNorm P.asIdeal).Prime} \
        {P | ¬ IsCoprime (P.asIdeal.under (𝓞 K)) m}).primeIdealZetaSum s ≤
      Module.finrank K M * (normPrimesCoprime K M m).primeIdealZetaSum s := by
  classical
  set G := ({P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | (Ideal.absNorm P.asIdeal).Prime} \
        {P | ¬ IsCoprime (P.asIdeal.under (𝓞 K)) m}) with hG
  have hmem : ∀ P ∈ G, underPrime K P ∈ normPrimesCoprime K M m := by
    intro P hP
    obtain ⟨h1, h2⟩ := hP
    have h2' : IsCoprime (P.asIdeal.under (𝓞 K)) m := not_not.mp h2
    have : P.asIdeal.IsMaximal := P.isMaximal
    exact ⟨h2', P.asIdeal, P.isMaximal, (relNorm_eq_under_of_prime_norm P h1).1⟩
  let ψ : G → normPrimesCoprime K M m := fun P => ⟨underPrime K P.1, hmem P.1 P.2⟩
  have hnorm : ∀ P : G, (Ideal.absNorm (ψ P).1.asIdeal : ℝ) = Ideal.absNorm P.1.asIdeal := by
    intro P
    exact_mod_cast (relNorm_eq_under_of_prime_norm (K := K) P.1 P.2.1).2
  let g : normPrimesCoprime K M m → ℝ := fun v => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)
  have hg0 : ∀ v, 0 ≤ g v := fun v => by positivity
  have hgs : Summable g := (summable_prime_abs_norm_neg_rpow K hs).subtype _
  have hFiberCard : ∀ (u : Finset G) (v : normPrimesCoprime K M m),
      ((u.filter (fun P => ψ P = v)).card : ℝ) ≤ Module.finrank K M := by
    intro u v
    have hNeBot : v.1.asIdeal ≠ ⊥ := v.1.ne_bot
    have : v.1.asIdeal.IsMaximal := v.1.isMaximal
    have : NoZeroSMulDivisors (𝓞 K) (𝓞 M) := ⟨fun {c x} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      rcases h with h | h
      · exact Or.inl ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)) (by rw [h, map_zero]))
      · exact Or.inr h⟩
    have hc := Ideal.card_primesOverFinset_le_finrank (𝓞 M) K M hNeBot
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card_of_injOn (fun P => P.1.asIdeal) ?_ ?_) hc)
    · intro P hP
      have hFilter := (Finset.mem_filter.mp hP).2
      rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hNeBot]
      refine ⟨P.1.isPrime, ⟨?_⟩⟩
      rw [← hFilter]
      rfl
    · intro P _ Q _ h
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h)
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def]
  refine Real.tsum_le_of_sum_le (fun P => by positivity) (fun u => ?_)
  calc ∑ P ∈ u, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) = ∑ P ∈ u, g (ψ P) := by
        refine Finset.sum_congr rfl fun P _ => ?_
        simp only [g, hnorm]
    _ = ∑ v ∈ u.image ψ, ∑ P ∈ u with ψ P = v, g (ψ P) :=
        (Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem ψ hP) _).symm
    _ ≤ ∑ v ∈ u.image ψ, (Module.finrank K M : ℝ) * g v := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
          Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hFiberCard u v) (hg0 v)
    _ = (Module.finrank K M : ℝ) * ∑ v ∈ u.image ψ, g v := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank K M : ℝ) * ∑' v, g v :=
        mul_le_mul_of_nonneg_left (hgs.sum_le_tsum _ (fun v _ => hg0 v)) (by positivity)

theorem prime_norm_zeta_sum_le_degree_mul (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | (Ideal.absNorm P.asIdeal).Prime}.primeIdealZetaSum s ≤
        Module.finrank K M * (normPrimesCoprime K M m).primeIdealZetaSum s + C := by
  classical
  set badPrimes := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | ¬ IsCoprime (P.asIdeal.under (𝓞 K)) m}
    with hSetDef
  have hFinite : badPrimes.Finite := by
    have hI : m.map (algebraMap (𝓞 K) (𝓞 M)) ≠ 0 := Ideal.map_ne_bot_of_ne_bot hm
    refine (Ideal.finite_factors hI).subset ?_
    intro P hP
    simp only [hSetDef, Set.mem_ofPred_eq] at hP ⊢
    have : P.asIdeal.IsMaximal := P.isMaximal
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    exact le_of_not_isCoprime _ _ inferInstance hP
  refine ⟨badPrimes.ncard, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := by linarith
  set DerivationTools := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | (Ideal.absNorm P.asIdeal).Prime}
  calc DerivationTools.primeIdealZetaSum s ≤ ((DerivationTools \ badPrimes) ∪ badPrimes).primeIdealZetaSum s :=
        primeIdealZetaSum_mono (fun P hP => by
          by_cases h : P ∈ badPrimes
          · exact Or.inr h
          · exact Or.inl ⟨hP, h⟩) hs
    _ ≤ (DerivationTools \ badPrimes).primeIdealZetaSum s + badPrimes.primeIdealZetaSum s :=
        primeIdealZetaSum_union_le _ _ hs
    _ ≤ Module.finrank K M * (normPrimesCoprime K M m).primeIdealZetaSum s + badPrimes.ncard :=
        add_le_add (prime_norm_zeta_sum_le_split m s hs) (NumberField.Set.primeIdealZetaSum_le_card_of_finite hFinite hs0)

end ResidueRing

end RayNormReciprocity

end Deduction2
