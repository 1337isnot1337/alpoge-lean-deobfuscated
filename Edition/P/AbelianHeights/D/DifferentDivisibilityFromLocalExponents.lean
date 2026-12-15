/- Reading edition
Converts local exponent bounds into ideal divisibility for the different using prime
factor multiplicities and preservation of divisibility under ideal extension.
-/

module
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module UniqueFactorizationMonoid

private lemma pow_dvd_iff_le_factor_count {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma ideal_map_dvd_of_dvd {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem different_dvd_of_exponent_bound : differentDvdOfExponent := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with hLiftEq
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have hDifferentNeBot : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hDifferentNeBot hX, Multiset.le_iff_count]
  intro P
  by_cases hMem117 : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem hMem117]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P hMem117
  have hPirr : Irreducible P := hPprime.irreducible
  have hPNeBot : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hMem117
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have hPDvdDiff : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors hMem117
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hPNeBot
  have hwMemS : w ∈ S := by
    by_contra hwMemS
    exact dvd_differentIdeal_iff.mp hPDvdDiff (hS w inferInstance hw hwMemS P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have hMapNeBot : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have hNCastNe : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr hNCastNe
  have hwIrred : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (pow_dvd_iff_le_factor_count hwIrred hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [pow_dvd_iff_le_factor_count hwIrred hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := hMapNeBot _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (pow_dvd_iff_le_factor_count hPirr hY m).mpr le_rfl
  have hNotDvd : ¬ P ^ (m + 1) ∣ Y := by
    rw [pow_dvd_iff_le_factor_count hPirr hY]
    omega
  have hnd := hloc F L P hPNeBot (c + 1) m hnj hm1 hNotDvd
  rw [pow_dvd_iff_le_factor_count hPirr hDifferentNeBot] at hnd
  have hSpanEq : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, hLiftEq, hSpanEq]
    exact mul_dvd_mul (ideal_map_dvd_of_dvd f hc)
      (ideal_map_dvd_of_dvd f (Finset.dvd_prod_of_mem _ hwMemS))
  have hPowDvd := (pow_dvd_iff_le_factor_count hPirr hX m).mp (hm1.trans hYX)
  omega

end ArithmeticCore.AbelianHeights2
