/- Reading edition
Combines prime ideal power estimates to bound the norm of a two-generator ideal and
constructs uniformizers with explicit coordinate and house bounds.
-/

module
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.U.UniformizerAvoidingOtherPrimes

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData

namespace PrimePowerBounds2
variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem ideal_le_of_prime_power_bounds {I J : Ideal R} (hI : I ≠ ⊥)
    (h : ∀ 𝔯 : Ideal R, 𝔯.IsPrime → 𝔯 ≠ ⊥ → ∀ m : ℕ, I ≤ 𝔯 ^ m → J ≤ 𝔯 ^ m) : J ≤ I := by
  classical
  rcases eq_or_ne J ⊥ with rfl | hIndexJ
  · exact bot_le
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hIndexJ,
    Multiset.le_iff_count]
  intro 𝔯
  by_cases hPrimeIdeal : 𝔯 ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hp : Prime 𝔯 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 hPrimeIdeal
    have hMultiplicityIEqCount := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI
    have hMultiplicityEqCount := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hIndexJ
    rw [normalize_eq] at hMultiplicityIEqCount hMultiplicityEqCount
    have h1 : 𝔯 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔯 ∣ I :=
      pow_dvd_of_le_emultiplicity (by rw [hMultiplicityIEqCount])
    have h2 := h 𝔯 (Ideal.isPrime_of_prime hp) hp.ne_zero _ (Ideal.le_of_dvd h1)
    have h3 := le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 h2)
    rw [hMultiplicityEqCount] at h3
    exact_mod_cast h3
  · rw [Multiset.count_eq_zero.2 hPrimeIdeal]
    exact Nat.zero_le _

theorem mem_pow_iff_le_emultiplicity {𝔯 : Ideal R} {x : R} {m : ℕ} :
    x ∈ 𝔯 ^ m ↔ (m : ℕ∞) ≤ emultiplicity 𝔯 (Ideal.span {x}) := by
  rw [← Ideal.dvd_span_singleton]
  exact ⟨le_emultiplicity_of_pow_dvd, pow_dvd_of_le_emultiplicity⟩

theorem mul_notMem_prime_pow_succ {𝔯 : Ideal R} (hPrimeIdeal : Prime 𝔯) {x y : R} {a b : ℕ}
    (hx : x ∉ 𝔯 ^ (a + 1)) (hy : y ∉ 𝔯 ^ (b + 1)) : x * y ∉ 𝔯 ^ (a + b + 1) := by
  rw [mem_pow_iff_le_emultiplicity] at hx hy ⊢
  rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hPrimeIdeal]
  generalize emultiplicity 𝔯 (Ideal.span {x}) = u at hx ⊢
  generalize emultiplicity 𝔯 (Ideal.span {y}) = w at hy ⊢
  induction u using ENat.recTopCoe with
  | top => simp at hx
  | coe u =>
    induction w using ENat.recTopCoe with
    | top => simp at hy
    | coe w =>
      norm_cast at hx hy ⊢
      omega

theorem prod_notMem_prime_pow_succ {ι : Type*} {𝔯 : Ideal R} (hPrimeIdeal : Prime 𝔯) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∉ 𝔯 ^ (o i + 1)) : ∏ i ∈ s, f i ∉ 𝔯 ^ (∑ i ∈ s, o i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_add, pow_one]
    exact (Ideal.ne_top_iff_one 𝔯).1 (Ideal.isPrime_of_prime hPrimeIdeal).ne_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_notMem_prime_pow_succ hPrimeIdeal (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_mem_pow_sum {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ 𝔯 ^ o i) : ∏ i ∈ s, f i ∈ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_le_pow_sum {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (Q : ι → Ideal R) (o : ι → ℕ)
    (h : ∀ i ∈ s, Q i ≤ 𝔯 ^ o i) : ∏ i ∈ s, Q i ≤ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mono (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end PrimePowerBounds2

open PrimePowerBounds2

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem absNorm_suffix_sum_ideal_le (q₀ : Nat.Primes) (e n : ℕ) (π : ℕ → 𝓞 L) (primeIdealZero primeIdealOne : Ideal (𝓞 L))
    (h₀ : Ideal.absNorm primeIdealZero = q₀) (h₁ : Ideal.absNorm primeIdealOne = q₀) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hπ₀ : π 0 ∈ primeIdealZero ∧ π 0 ∉ primeIdealZero ^ 2) (hπ₁ : ∀ k, 1 ≤ k → k < n → π k ∈ primeIdealOne ∧ π k ∉ primeIdealOne ^ 2)
    (hPiZeroAvoidsOtherPrimes : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ primeIdealZero → π 0 ∉ 𝔯)
    (hFirst9 : ∀ k, 1 ≤ k → k < n → ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ primeIdealOne →
      π k ∉ 𝔯) :
    Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n,
        (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k n, π j,
      (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ n}) ≤ (q₀ : ℕ) ^ n := by
  classical
  set s : 𝓞 L := ((q₀ : ℕ) : 𝓞 L) ^ (2 * e) with hs
  set f : ℕ → 𝓞 L := fun k => s ^ k * ∏ j ∈ Finset.Ico k n, π j with hf
  set Q : ℕ → Ideal (𝓞 L) := fun j => if j = 0 then primeIdealZero else primeIdealOne with hQ
  have hmem : ∀ j < n, π j ∈ Q j ∧ π j ∉ Q j ^ 2 := by
    intro j hj
    by_cases h : j = 0
    · subst h; simpa [Q] using hπ₀
    · simpa [Q, h] using hπ₁ j (Nat.one_le_iff_ne_zero.2 h) hj
  have hout : ∀ j < n, ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ Q j → π j ∉ 𝔯 := by
    intro j hj 𝔯 h1 h2 h3
    by_cases h : j = 0
    · subst h; exact hPiZeroAvoidsOtherPrimes 𝔯 h1 h2 (by simpa [Q] using h3)
    · exact hFirst9 j (Nat.one_le_iff_ne_zero.2 h) hj 𝔯 h1 h2 (by simpa [Q, h] using h3)
  have hIndexJ : Ideal.absNorm (∏ j ∈ Finset.range n, Q j) = (q₀ : ℕ) ^ n := by
    rw [map_prod, Finset.prod_congr rfl (g := fun _ => (q₀ : ℕ)) (fun j _ => by
      by_cases h : j = 0 <;> simp [Q, h, h₀, h₁])]
    simp
  have hQCastNeZero : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.prop.ne_zero
  have hSPowMemSpan : s ^ n ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hSumMemSpan : ∑ k ∈ Finset.range n, f k ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hI : Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hSPowMemSpan
    exact pow_ne_zero _ (pow_ne_zero _ hQCastNeZero) hSPowMemSpan
  have hle : ∏ j ∈ Finset.range n, Q j ≤ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} := by
    refine ideal_le_of_prime_power_bounds hI fun 𝔯 hPrimeIdeal hNonzero m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hp : Prime 𝔯 := Ideal.prime_of_isPrime hNonzero hPrimeIdeal
    have hSPowMemR : s ^ n ∈ 𝔯 := Ideal.pow_le_self hm0.ne' (hm hSPowMemSpan)
    have hqr : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 := hPrimeIdeal.mem_of_pow_mem _ (hPrimeIdeal.mem_of_pow_mem _ hSPowMemR)
    set o : ℕ → ℕ := fun j => if 𝔯 = Q j then 1 else 0 with ho
    have hOLeOne : ∀ j, o j ≤ 1 := fun j => by by_cases h : 𝔯 = Q j <;> simp [o, h]
    have hPiMemRPow : ∀ j < n, π j ∈ 𝔯 ^ o j := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]; exact (hmem j hj).1
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have hnot : ∀ j < n, π j ∉ 𝔯 ^ (o j + 1) := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, h]; exact (hmem j hj).2
      · rw [show o j = 0 from if_neg h, zero_add, pow_one]; exact hout j hj 𝔯 hPrimeIdeal hqr h
    have hQLePow : ∀ j, Q j ≤ 𝔯 ^ o j := fun j => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact le_top
    set V := ∑ j ∈ Finset.range n, o j with hV
    have hTermsMem : ∀ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := by
      intro k hk
      have hOneLeK : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hk)
      have hKLtN : k < n := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      have hsk : s ^ k ∈ 𝔯 ^ (2 * e * k) := by
        rw [hs, ← pow_mul]; exact Ideal.pow_mem_pow hqr _
      have hP : ∏ j ∈ Finset.Ico k n, π j ∈ 𝔯 ^ (∑ j ∈ Finset.Ico k n, o j) :=
        prod_mem_pow_sum _ _ _ _ fun j hj => hPiMemRPow j (Finset.mem_Ico.1 hj).2
      have hsum : ∑ j ∈ Finset.range k, o j + ∑ j ∈ Finset.Ico k n, o j = V :=
        Finset.sum_range_add_sum_Ico _ hKLtN.le
      have hk : ∑ j ∈ Finset.range k, o j ≤ k := by
        calc ∑ j ∈ Finset.range k, o j ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => hOLeOne j
          _ = k := by simp
      have hSuccLe : k + 1 ≤ 2 * e * k := by
        have := Nat.mul_le_mul_right k he
        rw [one_mul] at this
        nlinarith
      refine Ideal.pow_le_pow_right (show V + 1 ≤ 2 * e * k + ∑ j ∈ Finset.Ico k n, o j by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul hsk hP
    have hMLeV : m ≤ V := by
      by_contra hlt
      push_neg at hlt
      have hbe : ∑ k ∈ Finset.range n, f k ∈ 𝔯 ^ (V + 1) := Ideal.pow_le_pow_right hlt (hm hSumMemSpan)
      have hSumMem : ∑ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := Ideal.sum_mem _ hTermsMem
      have h0 : f 0 ∈ 𝔯 ^ (V + 1) := by
        have := Ideal.sub_mem _ hbe hSumMem
        rwa [← Finset.add_sum_erase _ f (Finset.mem_range.2 hn), add_sub_cancel_right] at this
      apply prod_notMem_prime_pow_succ hp (Finset.range n) π o (fun j hj => hnot j (Finset.mem_range.1 hj))
      have hFZero : f 0 = ∏ j ∈ Finset.range n, π j := by
        rw [hf]; simp only [pow_zero, one_mul]; rw [Finset.range_eq_Ico]
      rwa [hFZero] at h0
    calc ∏ j ∈ Finset.range n, Q j ≤ 𝔯 ^ V := prod_le_pow_sum _ _ _ _ fun j _ => hQLePow j
      _ ≤ 𝔯 ^ m := Ideal.pow_le_pow_right hMLeV
  have hdvd : Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n}) ∣ (q₀ : ℕ) ^ n := by
    rw [← hIndexJ]; exact map_dvd _ (Ideal.dvd_iff_le.2 hle)
  exact Nat.le_of_dvd (pow_pos q₀.prop.pos _) hdvd

theorem exists_uniformizer_house_lt_sq (b : Module.Basis D ℤ (𝓞 L)) (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (hIdealPrime : 𝔮.IsPrime)
    (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      maxCoordAbs b π < (q₀ : ℕ) ^ 2 := by
  obtain ⟨π, h1, h2, h3⟩ := UniformizerConstruction.exists_uniformizer_not_mem_other q₀ 𝔮 hIdealPrime hq
  haveI : NeZero ((q₀ : ℕ) ^ 2) := ⟨pow_ne_zero _ q₀.prop.ne_zero⟩
  set π' := lift2 b (coordReduce b ((q₀ : ℕ) ^ 2) π)
  have hd : π - π' ∈ Ideal.span {(((q₀ : ℕ) ^ 2 : ℕ) : 𝓞 L)} := by
    rw [← coordReduce_eq_zero_iff b, ← coordReduceHom_apply b, map_sub, coordReduceHom_apply, coordReduceHom_apply, coordReduce_integerLift, sub_self]
  have hDiffMem : ∀ K : Ideal (𝓞 L), ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ K → π - π' ∈ K := fun K hK =>
    (Ideal.span_singleton_le_iff_mem K).2 (by rw [Nat.cast_pow]; exact hK) hd
  have hSqMem : ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ 𝔮 ^ 2 := Ideal.pow_mem_pow hq 2
  have hπ' : π' = π - (π - π') := by ring
  refine ⟨π', ?_, ?_, ?_, maxCoordAbs_integerLift_lt b _⟩
  · rw [hπ']; exact 𝔮.sub_mem h1 (Ideal.pow_le_self two_ne_zero (hDiffMem _ hSqMem))
  · intro h; exact h2 (by rw [show π = π' + (π - π') by ring]; exact Ideal.add_mem _ h (hDiffMem _ hSqMem))
  · intro 𝔯 hr hqr hNonzero h
    exact h3 𝔯 hr hqr hNonzero (by
      rw [show π = π' + (π - π') by ring]
      exact Ideal.add_mem _ h (hDiffMem _ (Ideal.pow_le_self two_ne_zero (Ideal.pow_mem_pow hqr 2))))

theorem exists_uniformizer_house_le {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : IntegralBasisBounds2 b c) (q₀ : Nat.Primes)
    (𝔮 : Ideal (𝓞 L)) (hIdealPrime : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      NumberField.house (π : L) ≤ c ^ 2 * ((q₀ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨π, h1, h2, h3, h4⟩ := exists_uniformizer_house_lt_sq b q₀ 𝔮 hIdealPrime hq
  refine ⟨π, h1, h2, h3, (hb.house_le_maxCoordAbs π).trans ?_⟩
  have : (maxCoordAbs b π : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4.le
  exact mul_le_mul_of_nonneg_left this (sq_nonneg c)

end ZeroEstimates.Field.ChainGluingData
