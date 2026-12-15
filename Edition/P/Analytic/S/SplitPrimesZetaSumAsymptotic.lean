/- Reading edition
Counts primes above unramified split primes and compares zeta sums of K and F, showing the
degree times the zeta sum over coprime split primes equals log 1/(s−1) up to bounded
error.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormPrimeSets
import P.Analytic.P.PrimeIdealZetaSummability
import P.Analytic.P.PrimeIdealZetaSumMonotonicity
import P.Analytic.D.DedekindZetaLogAsymptoticNearOne
import P.Analytic.L.LogDedekindZetaBelowPrimeIdealSum
import P.Analytic.N.NonPrimeNormPrimeZetaBounded
import P.Analytic.P.PrimeNormZetaSumDegreeBound
import P.Analytic.R.RamifiedPrimesFiniteness
import P.Analytic.F.FrobeniusAtUnramifiedPrimes
import P.Analytic.P.PrimeIdealSumBelowLogDedekindZeta

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma unramified_split_primesOver_card_norm {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hExistsMaximalNorm : ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal)
    (hUnramified3 : ¬ isRamifiedPrime K F p.asIdeal) :
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card = Module.finrank K F ∧
      ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F), Ideal.absNorm P = Ideal.absNorm p.asIdeal := by
  obtain ⟨Q, hQ, hN⟩ := hExistsMaximalNorm
  have hpMaximal : p.asIdeal.IsMaximal := p.isMaximal
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have hqm : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))
  rw [hN] at h1
  have hqp : Q.under (𝓞 K) = p.asIdeal := by
    have hle : Q.under (𝓞 K) ≤ p.asIdeal := by
      have : (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) ≤ p.asIdeal := h1.ge
      have hpp : p.asIdeal.IsPrime := hpMaximal.isPrime
      exact Ideal.IsPrime.le_of_pow_le this
    exact hqm.eq_of_le hpMaximal.ne_top hle
  have hlo : Q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have hf1 : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [hqp] at h1
    have h2 : Ideal.absNorm p.asIdeal ^ Q.inertiaDeg (𝓞 K) = Ideal.absNorm p.asIdeal ^ 1 := by
      rw [pow_one, ← map_pow, ← h1]
    have h3 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have a1 : Ideal.absNorm p.asIdeal ≠ 0 := by
        rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have a2 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpMaximal.ne_top
      omega
    exact Nat.pow_right_injective h3 h2
  have hInertiaBot : Q.inertia Gal(F/K) = ⊥ := by
    by_contra h
    exact hUnramified3 ⟨Q, hQ, hqp, h⟩
  have he1 : Q.ramificationIdx (𝓞 K) = 1 := (Chebotarev.inertia_trivial_iff_unramified).mp hInertiaBot
  have hPrimeDecomposition := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F) Gal(F/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(F/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(F/K), he1, hf1, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at hPrimeDecomposition
  refine ⟨?_, ?_⟩
  · rw [← hPrimeDecomposition, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have hPMaximal : P.IsMaximal := hPp.isMaximal hP0
    have e1 := Ideal.relNorm_eq_pow_of_isMaximal P p.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P Q Gal(F/K), hf1, pow_one] at e1
    rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 F) (I := P), e1]

private lemma heightOneSpectrum_asIdeal_injective (R : Type) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
  fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

private lemma sum_primes_over_norm {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℝ)
    (hnorm : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F),
      Ideal.absNorm P = Ideal.absNorm p.asIdeal) :
    ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).preimage
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
        ((heightOneSpectrum_asIdeal_injective (𝓞 F)).injOn),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ((IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card : ℝ) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  rw [Finset.sum_preimage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) _ _
    (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))]
  · rw [Finset.sum_congr rfl (fun P hP => by rw [hnorm P hP]), Finset.sum_const, nsmul_eq_mul]
  · intro I hI hr
    exfalso
    apply hr
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hI
    obtain ⟨hIp, hIExtra⟩ := hI
    exact ⟨⟨I, hIp, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩, rfl⟩

private lemma finrank_mul_zetaSum_le_univ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hA : ∀ p ∈ A, (∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal) ∧
      ¬ isRamifiedPrime K F p.asIdeal) (s : ℝ) (hs : 1 < s) :
    (Module.finrank K F : ℝ) * A.primeIdealZetaSum s ≤
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).primeIdealZetaSum s := by
  classical
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← tsum_mul_left,
    tsum_univ fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) (fun u => ?_)
  let fib : A → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun p =>
    (IsDedekindDomain.primesOverFinset p.1.asIdeal (𝓞 F)).preimage
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      ((heightOneSpectrum_asIdeal_injective (𝓞 F)).injOn)
  have hWeightedNormEq : ∀ p : A, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    intro p
    obtain ⟨hc, hn⟩ := unramified_split_primesOver_card_norm p.1 (hA p.1 p.2).1 (hA p.1 p.2).2
    rw [sum_primes_over_norm p.1 s hn, hc]
  have hdisj : (u : Set A).PairwiseDisjoint fib := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
    simp only [fib, Finset.mem_preimage] at hP hQ
    rw [IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot] at hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff q.1.ne_bot] at hQ
    obtain ⟨_, hPl⟩ := hP
    obtain ⟨_, hQl⟩ := hQ
    have e1 := Ideal.over_def P.asIdeal p.1.asIdeal
    have e2 := Ideal.over_def P.asIdeal q.1.asIdeal
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (e1.trans e2.symm))
  calc ∑ p ∈ u, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ u, ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun p _ => hWeightedNormEq p
    _ = ∑ P ∈ u.biUnion fib, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (ResidueRing.summable_prime_abs_norm_neg_rpow F hs).sum_le_tsum _ (fun _ _ => by positivity)


theorem splitPrimes_zetaSum_log_asymptotic {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Module.finrank K F : ℝ) * (ResidueRing.normPrimesCoprime K F m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := ResidueRing.log_dedekindZeta_near_one_bounded F
  obtain ⟨fieldConstant, h2⟩ := ResidueRing.log_dedekindZeta_le_primeIdealZetaSum F
  obtain ⟨embeddingConstant, h3⟩ := ResidueRing.nonprime_norm_zeta_sum_bounded F
  obtain ⟨diagonalConstant, h4⟩ := ResidueRing.prime_norm_zeta_sum_le_degree_mul (K := K) (M := F) hm
  obtain ⟨zetaConstant, h5⟩ := PrimeZetaUpperComparison.primeIdealZetaSum_le_log_dedekindZeta F
  obtain ⟨R, hR⟩ := NormIndex.exists_finset_ramified_primes (K := K) (M := F)
  set B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {v | isRamifiedPrime K F v.asIdeal}
    with hB
  have hBf : B.Finite := by
    refine (R.finite_toSet.preimage (heightOneSpectrum_asIdeal_injective (𝓞 K)).injOn).subset ?_
    intro v hWitness
    exact (hR v.asIdeal).mpr ⟨v.isMaximal, hWitness⟩
  set n : ℝ := (Module.finrank K F : ℝ) with hn
  have hnNonneg : 0 ≤ n := by positivity
  refine ⟨|C1| + |fieldConstant| + |embeddingConstant| + |diagonalConstant| + |zetaConstant| + n * B.ncard, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with s hsC hs
  obtain ⟨_, _, habs⟩ := hsC
  have hs : 1 < s := hs
  set S := ResidueRing.normPrimesCoprime K F m
  set L := Real.log (1 / (s - 1))
  set U := (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  set primeNormIdeals := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (Ideal.absNorm P.asIdeal).Prime}
  set nonprimeNormIdeals := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  have hU : U.primeIdealZetaSum s ≤ primeNormIdeals.primeIdealZetaSum s + nonprimeNormIdeals.primeIdealZetaSum s := by
    calc U.primeIdealZetaSum s ≤ (primeNormIdeals ∪ nonprimeNormIdeals).primeIdealZetaSum s :=
          ResidueRing.primeIdealZetaSum_mono (fun P _ => by
            by_cases h : (Ideal.absNorm P.asIdeal).Prime
            · exact Or.inl h
            · exact Or.inr h) hs
      _ ≤ _ := ResidueRing.primeIdealZetaSum_union_le _ _ hs
  have hLSubZetaLe : L - n * S.primeIdealZetaSum s ≤ |C1| + |fieldConstant| + |embeddingConstant| + |diagonalConstant| := by
    have a := (h2 s hs).2.2
    have b := h3 s hs
    have c := h4 s hs
    have d := (abs_sub_le_iff.mp habs).2
    linarith [le_abs_self C1, le_abs_self fieldConstant, le_abs_self embeddingConstant, le_abs_self diagonalConstant]
  have hZetaSubLLe : n * S.primeIdealZetaSum s - L ≤ |C1| + |zetaConstant| + n * B.ncard := by
    have hsub : S ⊆ (S \ B) ∪ B := fun v hWitness => by
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hWitness, h⟩
    have e1 : S.primeIdealZetaSum s ≤ (S \ B).primeIdealZetaSum s + B.primeIdealZetaSum s :=
      (ResidueRing.primeIdealZetaSum_mono hsub hs).trans (ResidueRing.primeIdealZetaSum_union_le _ _ hs)
    have e2 : B.primeIdealZetaSum s ≤ B.ncard :=
      NumberField.Set.primeIdealZetaSum_le_card_of_finite hBf (by linarith)
    have hZetaDiffLe : n * (S \ B).primeIdealZetaSum s ≤ U.primeIdealZetaSum s :=
      finrank_mul_zetaSum_le_univ (S \ B) (fun p hp => ⟨hp.1.2, hp.2⟩) s hs
    have hZetaEstimate := h5 s hs
    have d := (abs_sub_le_iff.mp habs).1
    have hZetaLeDiffAdd : n * S.primeIdealZetaSum s ≤ n * (S \ B).primeIdealZetaSum s + n * B.ncard := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hnNonneg
    linarith [le_abs_self C1, le_abs_self zetaConstant]
  have hB0 : 0 ≤ n * (B.ncard : ℝ) := mul_nonneg hnNonneg (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [abs_nonneg fieldConstant, abs_nonneg embeddingConstant, abs_nonneg diagonalConstant]
  · linarith [abs_nonneg zetaConstant, hB0]

end

end RayNormReciprocity

end Deduction2
