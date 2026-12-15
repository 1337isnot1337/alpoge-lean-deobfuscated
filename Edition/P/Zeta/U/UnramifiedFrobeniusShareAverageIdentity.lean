/- Reading edition
Proves that at a rational prime not dividing the discriminant of a Galois number field,
weighting a function of automorphism powers by Frobenius shares equals the average
Frobenius value at that prime.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness
public import P.Zeta.P.PrimesAboveIntegersAndGaloisInvariance
public import P.Zeta.U.UnramifiedFrobeniusPowerUniqueness

@[expose] public section

namespace ZetaTheory.LocalFactors.CharacterMap

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem sum_frobeniusShare_mul_eq_average (φ : Gal(M/ℚ) → ℂ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hWitness : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (hj : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (ZeroEstimates.frobeniusShare M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      averageFrobeniusValue (K := ℚ) φ v j := by
  classical
  have hp : (Ideal.absNorm v.asIdeal).Prime := abs_norm_prime_rat v
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  set p := Ideal.absNorm v.asIdeal with hpDef
  set S : Set (Ideal (𝓞 M)) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) with hS4
  have hS : S.Finite := Chebotarev2.finite_primes_over_prime hp
  have hex : ∀ Q : Ideal (𝓞 M), ∃ σ : Gal(M/ℚ), Q ∈ S → IsArithFrobAt ℤ σ Q := fun Q => by
    by_cases hQ : Q ∈ S
    · obtain ⟨σ, hσ⟩ := Chebotarev2.exists_arith_frob_at_of_mem_primes_over hp hQ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hQ⟩
  choose fr hfr using hex
  have hFrobUnique : ∀ Q ∈ S, ∀ c : Gal(M/ℚ), IsArithFrobAt ℤ c Q ↔ c = fr Q := by
    intro Q hQ c
    have h1 := LocalCase.unramified_frob_pow_congr_iff hp hWitness hQ (hfr Q hQ) 1 c
    rw [pow_one, pow_one] at h1
    rw [← h1]
    simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, Chebotarev2.card_int_quot_under_eq_prime hp hQ]
  have hinj : Function.Injective (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hF : frobeniusPrimePairs (L := M) v j = (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) '' S := by
    ext ⟨Q, g⟩
    simp only [frobeniusPrimePairs, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    rw [hcard]
    constructor
    · rintro ⟨hQp, hAbove4, hg⟩
      have hQ : Q ∈ S := (Chebotarev2.isPrime_comap_iff_mem_primesOver v Q).1 ⟨hQp, hAbove4⟩
      exact ⟨Q, hQ, rfl, ((LocalCase.unramified_frob_pow_congr_iff hp hWitness hQ (hfr Q hQ) j g).1 hg).symm⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hQp, hAbove4⟩ := (Chebotarev2.isPrime_comap_iff_mem_primesOver v Q').2 hQ'
      exact ⟨hQp, hAbove4, (LocalCase.unramified_frob_pow_congr_iff hp hWitness hQ' (hfr Q' hQ') j _).2 rfl⟩
  have hGaloisCoeffEq : ∀ c : Gal(M/ℚ), (ZeroEstimates.frobeniusShare M c p : ℂ) =
      ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) / (hS.toFinset.card : ℂ) := by
    intro c
    have e1 : Nat.card {P : Ideal (𝓞 M) // P ∈ S ∧ IsArithFrobAt ℤ c P} =
        (hS.toFinset.filter (fun Q => fr Q = c)).card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨h.1, ((hFrobUnique P h.1 c).1 h.2).symm⟩,
          fun h => ⟨h.1, (hFrobUnique P h.1 c).2 h.2.symm⟩⟩)
    have e2 : Nat.card {P : Ideal (𝓞 M) // P ∈ S} = hS.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
    rw [ZeroEstimates.frobeniusShare, ite_eq_left ⟨hp, hWitness⟩, e1, e2]
    push_cast
    rfl
  have hSumByFrobenius : ∑ Q ∈ hS.toFinset, φ (fr Q ^ j) =
      ∑ c : Gal(M/ℚ), ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) * φ (c ^ j) := by
    rw [← Finset.sum_fiberwise hS.toFinset fr (fun Q => φ (fr Q ^ j))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [averageFrobeniusValue, hF, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective S hinj,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, hSumByFrobenius, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hGaloisCoeffEq c]
  ring

end ZetaTheory.LocalFactors.CharacterMap
