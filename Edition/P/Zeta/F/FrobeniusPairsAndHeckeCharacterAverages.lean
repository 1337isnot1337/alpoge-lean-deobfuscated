/- Reading edition
Establishes power, inertia, and Galois properties of Frobenius prime pairs and proves that
when a Galois character matches a Hecke character at finite primes its average Frobenius
value equals a character power.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace FrobeniusAverages

variable [IsGalois K L]

theorem pow_smul_sub_pow_mem_of_is_arith_frob_at {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem arith_frob_pow_mem_frob_pairs {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime]
    (hWitness : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) : (Q, σ ^ j) ∈ frobeniusPrimePairs (L := L) v j := by
  refine ⟨hQ, hWitness, fun y => ?_⟩
  have h := pow_smul_sub_pow_mem_of_is_arith_frob_at hσ j y
  rwa [show Q.under (𝓞 K) = v.asIdeal from hWitness] at h

theorem galois_conj_frob_pairs {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {Q : Ideal (𝓞 L)}
    {g τ : Gal(L/K)} (hg : (Q, g) ∈ frobeniusPrimePairs (L := L) v j)
    (hτ : (Q, τ) ∈ frobeniusPrimePairs (L := L) v j) : g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg.2.2 (τ⁻¹ • x)) (hτ.2.2 (τ⁻¹ • x))

theorem frobenius_pair_mem_properties {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {x : Ideal (𝓞 L) × Gal(L/K)}
    (hx : x ∈ frobeniusPrimePairs (L := L) v j) {h : Gal(L/K)} (hh : h ∈ x.1.inertia Gal(L/K)) :
    (x.1, h * x.2) ∈ frobeniusPrimePairs (L := L) v j := by
  refine ⟨hx.1, hx.2.1, fun y => ?_⟩
  have h2 := add_mem (hh (x.2 • y)) (hx.2.2 y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

end FrobeniusAverages

theorem average_frob_eq_hecke_char_pow [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K)
    (hc : matchesAtFinitePrimes ψ c) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    averageFrobeniusValue (fun g => (ψ g : ℂ)) v j = c.toFun v.asIdeal ^ j := by
  classical
  simp only [averageFrobeniusValue]
  set S := frobeniusPrimePairs (L := L) v j with hS4
  have hSFinite : S.Finite := by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod
      (Set.finite_univ (α := Gal(L/K)))).subset ?_
    rintro ⟨Q, g⟩ ⟨hQ, hWitness, -⟩
    exact ⟨⟨hQ, ⟨hWitness.symm⟩⟩, Set.mem_univ _⟩
  have hVMaximal := v.isMaximal
  obtain ⟨Q₀, hQZeroMaximal, hQLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ₀, hSigmaZeroFrob⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q₀
  have hFrobPowMemS : (Q₀, σ₀ ^ j) ∈ S := FrobeniusAverages.arith_frob_pow_mem_frob_pairs hQLiesOver.over.symm hSigmaZeroFrob j
  have hcard : (S.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem hFrobPowMemS hSFinite)
  set F := hSFinite.toFinset with hFDef
  have hmaps : ∀ x ∈ F, Prod.fst x ∈ F.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  have key : ∀ Q ∈ F.image Prod.fst, ∑ x ∈ F with x.1 = Q, (ψ x.2 : ℂ) =
      ∑ x ∈ F with x.1 = Q, c.toFun v.asIdeal ^ j := by
    intro Q hQ
    obtain ⟨x₀, hxZeroMem, rfl⟩ := Finset.mem_image.mp hQ
    have hx₀ : x₀ ∈ S := hSFinite.mem_toFinset.mp hxZeroMem
    haveI : x₀.1.IsPrime := hx₀.1
    have hUnderEqV : x₀.1.under (𝓞 K) = v.asIdeal := hx₀.2.1
    haveI : x₀.1.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under x₀.1 (by rw [hUnderEqV]; exact hVMaximal)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) x₀.1
    have hrec := hc x₀.1 σ hσ
    rw [hUnderEqV] at hrec
    have hτ : (x₀.1, σ ^ j) ∈ S := FrobeniusAverages.arith_frob_pow_mem_frob_pairs hx₀.2.1 hσ j
    by_cases hTrivialOnInertia : ∀ g ∈ x₀.1.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hTrivialOnInertia] at hrec
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
      have hxS : (x₀.1, x.2) ∈ S := by rw [← hxQ]; exact hSFinite.mem_toFinset.mp hxF
      have h1 := hTrivialOnInertia _ (FrobeniusAverages.galois_conj_frob_pairs hxS hτ)
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h1
      rw [hrec, h1, Units.val_pow_eq_pow_val]
    · rw [if_neg hTrivialOnInertia] at hrec
      rw [hrec, zero_pow (by omega), Finset.sum_const_zero]
      push_neg at hTrivialOnInertia
      obtain ⟨h₀, hh₀, hψ⟩ := hTrivialOnInertia
      have hFiberSumEq : ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) =
          ∑ x ∈ F with x.1 = x₀.1, (ψ h₀ : ℂ) * (ψ x.2 : ℂ) := by
        refine Finset.sum_nbij' (fun x => (x.1, h₀⁻¹ * x.2)) (fun x => (x.1, h₀ * x.2))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hSFinite.mem_toFinset.mpr ?_, hxQ⟩
          exact FrobeniusAverages.frobenius_pair_mem_properties (hSFinite.mem_toFinset.mp hxF) (hxQ ▸ inv_mem hh₀)
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hSFinite.mem_toFinset.mpr ?_, hxQ⟩
          exact FrobeniusAverages.frobenius_pair_mem_properties (hSFinite.mem_toFinset.mp hxF) (hxQ ▸ hh₀)
        · intro x _
          simp
        · intro x _
          simp
        · intro x _
          simp
      have ha : (ψ h₀ : ℂ) ≠ 1 := fun h => hψ (Units.val_eq_one.mp h)
      rw [← Finset.mul_sum] at hFiberSumEq
      have h2 : ((ψ h₀ : ℂ) - 1) * ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) = 0 := by
        rw [sub_mul, one_mul, ← hFiberSumEq, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
  have hsum : ∑ᶠ x ∈ S, (ψ x.2 : ℂ) = S.ncard * c.toFun v.asIdeal ^ j := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hSFinite, Set.ncard_eq_toFinset_card S hSFinite, ← hFDef,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

end ZetaTheory.LocalFactors
