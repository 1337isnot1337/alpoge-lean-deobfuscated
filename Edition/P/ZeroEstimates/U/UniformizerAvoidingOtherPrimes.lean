/- Reading edition
Constructs an algebraic integer of valuation one at a chosen prime ideal that avoids every
other prime ideal above the same rational prime.
-/

module
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData.UniformizerConstruction

variable {L : Type} [Field L] [NumberField L]

theorem exists_uniformizer_not_mem_other (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (hIdealPrime : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯 := by
  classical
  have hPrimeCastNeZero : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.2.ne_zero
  have hI0 : Ideal.span {((q₀ : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmem : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 →
      𝔯 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset := by
    intro 𝔯 hPrimeIdeal hr
    exact Multiset.mem_toFinset.2
      ((Ideal.mem_normalizedFactors_iff hI0).2 ⟨hPrimeIdeal, (Ideal.span_singleton_le_iff_mem _).2 hr⟩)
  have hQNeBot2 : 𝔮 ≠ ⊥ := by
    rintro rfl
    exact hPrimeCastNeZero ((Submodule.mem_bot _).1 hq)
  obtain ⟨π₀, hπ₀, hNotMemSq⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self 𝔮 hQNeBot2 hIdealPrime.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset) id
    (fun 𝔯 => if 𝔯 = 𝔮 then 2 else 1)
    (fun 𝔯 hPrimeIdeal => UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 (Multiset.mem_toFinset.1 hPrimeIdeal))
    (fun _ _ _ _ hij => hij)
    (fun 𝔯 => if (𝔯 : Ideal (𝓞 L)) = 𝔮 then π₀ else 1)
  have hSubMemSq : y - π₀ ∈ 𝔮 ^ 2 := by simpa using hy 𝔮 (hmem 𝔮 hIdealPrime hq)
  refine ⟨y, ?_, ?_, ?_⟩
  · have h1 : y - π₀ ∈ 𝔮 := Ideal.pow_le_self two_ne_zero hSubMemSq
    simpa using 𝔮.add_mem h1 hπ₀
  · intro hy2
    exact hNotMemSq (by simpa using (𝔮 ^ 2).sub_mem hy2 hSubMemSq)
  · intro 𝔯 hPrimeIdeal hr hResidueEq hMemR3
    have h1 : y - 1 ∈ 𝔯 := by simpa [hResidueEq] using hy 𝔯 (hmem 𝔯 hPrimeIdeal hr)
    have h2 : (1 : 𝓞 L) ∈ 𝔯 := by simpa using 𝔯.sub_mem hMemR3 h1
    exact hPrimeIdeal.ne_top ((Ideal.eq_top_iff_one _).2 h2)

end ZeroEstimates.Field.ChainGluingData.UniformizerConstruction
