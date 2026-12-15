/- Reading edition
Transfers ideals of the rational integers to ℤ via absolute norms, identifies primes and
valuations with divisibility, and bounds the truncated count of an integer point by the
log of the radical of the coordinate product.
-/

module
public import P.Vojta.H.HyperplaneUnitEquationPair

@[expose] public section

namespace ArithmeticCore.V.PairHeightApplications

open NumberField IsDedekindDomain MvPolynomial StatementData

noncomputable def ratIntegersEquiv : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem map_mem_map_equiv_iff (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    ratIntegersEquiv x ∈ I.map ratIntegersEquiv ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective ratIntegersEquiv ratIntegersEquiv.surjective).1 h
    exact ratIntegersEquiv.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem ratIntegersEquiv

theorem abs_norm_map_equiv2 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map ratIntegersEquiv) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map ratIntegersEquiv) ratIntegersEquiv rfl).toEquiv

theorem span_abs_norm_eq_map (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map ratIntegersEquiv := by
  rw [abs_norm_map_equiv2]
  exact Int.ideal_span_absNorm_eq_self _

theorem int_mem_iff_abs_norm_dvd (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_abs_norm_eq_map, ← map_mem_map_equiv_iff, map_intCast, Int.cast_id]

theorem abs_norm_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hMapPrime : (v.asIdeal.map ratIntegersEquiv).IsPrime := Ideal.map_isPrime_of_equiv ratIntegersEquiv
  rw [← span_abs_norm_eq_map] at hMapPrime
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hMapPrime)

theorem valuation_ne_one_iff_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← int_mem_iff_abs_norm_dvd, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem abs_norm_injective : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map ratIntegersEquiv = w.asIdeal.map ratIntegersEquiv := by
    rw [← span_abs_norm_eq_map, ← span_abs_norm_eq_map, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← map_mem_map_equiv_iff, h', map_mem_map_equiv_iff]

variable {k : ℕ}

theorem bad_prime_dvd_product (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (hWitness : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (coordProduct2 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have hProdNeZero : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have hValOne : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((valuation_ne_one_iff_dvd v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := hWitness 0
    simp only [coordProduct2, map_prod, aeval_X, map_div₀, hValOne, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨abs_norm_prime v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hProdNeZero⟩

theorem trunc_count_le_log_radical (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (unitEquationPair k).truncCount2 (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (abcRadical (∏ j, a j).natAbs) := by
  unfold Pair.truncCount2
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (coordProduct2 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, hWitness, rfl⟩
    exact bad_prime_dvd_product a ha v hWitness
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    abs_norm_injective.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (abcRadical (∏ j, a j).natAbs : ℝ) := by
        rw [abcRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end ArithmeticCore.V.PairHeightApplications
