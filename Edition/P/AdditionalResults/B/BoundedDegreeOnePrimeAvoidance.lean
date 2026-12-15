/- Reading edition
Constructs a bounded rational prime outside a prescribed finite set with a degree-one
prime above it, avoiding divisors of the integral generator’s exponent.
-/

module
public import P.AdditionalResults.N.NewPrimeDividingShiftedNorms
public import P.AdditionalResults.P.PrimeIdealsDividingNorms
public import P.AdditionalResults.P.PrimesAvoidingExponentHaveDegreeOne
public import P.AdditionalResults.E.ExponentBoundForMonogenicGenerators
public import P.AdditionalResults.I.IntegralPrimitiveElementHouseBound

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primeSearchIntervalStart (d : ℕ) (S₀ B : ℝ) : ℕ := ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊

noncomputable def degreeOnePrimeBound (d : ℕ) (S₀ B : ℝ) : ℕ := (3 * primeSearchIntervalStart d S₀ B) ^ d

theorem exists_small_prime_of_exponent_cover (θ : 𝓞 K) {B : ℝ} (hProdAux12 : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (hExpSubLe : ∀ l, l.Prime → l ∣ RingOfIntegers.exponent θ → l ∈ S) {S₀ : ℝ} (hSGeOne : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ l ≤ degreeOnePrimeBound (finrank ℚ K) S₀ B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set N := primeSearchIntervalStart d S₀ B with hNSpec
  have hceil : 1000 * (d : ℝ) * S₀ ^ 2 + 2 * B ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := (house_nonneg _).trans hProdAux12
  have hDGeOne : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have hOneLe : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
  have h1 : 2 * B ≤ (N : ℝ) := by nlinarith
  have h2 : 1000 * (d : ℝ) * S₀ ^ 2 ≤ N := by linarith
  have hNPos : (0 : ℝ) < N := by nlinarith
  obtain ⟨n, hn, l, hl, hlNotMem, hdvd⟩ := exists_new_prime_dvd_norm θ hProdAux12 hS hSGeOne hsum h1 h2
  have hb := abs_norm_int_sub_bounds θ hProdAux12 h1 hn
  have habs : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
    have : (0 : ℝ) < ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := by
      rw [habs]
      exact lt_of_lt_of_le (by positivity) hb.1
    exact_mod_cast this
  have hle : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≤ (3 * N) ^ d := by
    have : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ d := by
      rw [habs]
      push_cast
      exact hb.2
    exact_mod_cast this
  obtain ⟨q, hq, hlq, hxq⟩ := exists_maximal_of_prime_dvd_norm hl hdvd
  have hlNotDvdExp : ¬ l ∣ RingOfIntegers.exponent θ := fun h => hlNotMem (hExpSubLe l hl h)
  exact ⟨l, hl, hlNotMem, (Nat.le_of_dvd hpos hdvd).trans hle, q, hq, hlq,
    absNorm_eq_prime_of_not_dvd_exponent θ hl hlq hlNotDvdExp hxq, n, hxq⟩

theorem exists_small_prime_avoiding_exponent (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (hProdAux12 : house (θ : K) ≤ B) {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (hSGeOne : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
      l ≤ degreeOnePrimeBound (finrank ℚ K) (S₀ + finrank ℚ K ^ 2 * Real.log (2 * B)) B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set m := RingOfIntegers.exponent θ with hm
  obtain ⟨hm0, hmSpec⟩ := exponent_pos_and_log_le θ hθ hB hProdAux12
  set S' := S ∪ m.primeFactors with hSumPrimeDef
  have hS' : ∀ l ∈ S', l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · exact Nat.prime_of_mem_primeFactors h
  have hExpSubLe : ∀ l, l.Prime → l ∣ m → l ∈ S' := fun l hl h =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hm0.ne'⟩)
  have hfac : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    have hLogSumEqLogProd : ∑ p ∈ m.primeFactors, Real.log p =
        Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [hLogSumEqLogProd]
    have hpp : 0 < ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpp)
      (by exact_mod_cast Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hsum' : ∑ l ∈ S', Real.log l ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := m.primeFactors)
      (f := fun l : ℕ => Real.log l)
    have hLogSumNonneg : 0 ≤ ∑ l ∈ S ∩ m.primeFactors, Real.log (l : ℝ) :=
      Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith
  have hOneLeCost2 : 1 ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ d ^ 2 * Real.log (2 * B) := by positivity
    linarith
  obtain ⟨l, hl, hlNotInS, hlb, hlDvd⟩ :=
    exists_small_prime_of_exponent_cover θ hProdAux12 hS' hExpSubLe hOneLeCost2 hsum'
  refine ⟨l, hl, fun h => hlNotInS (Finset.mem_union_left _ h), fun h => hlNotInS (hExpSubLe l hl h), hlb, hlDvd⟩

theorem exists_generator_and_small_prime {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ}
    (hSGeOne : 1 ≤ S₀) (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ primitiveElementHouseBound (discr K).natAbs ∧
      ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
        l ≤ degreeOnePrimeBound (finrank ℚ K)
          (S₀ + finrank ℚ K ^ 2 * Real.log (2 * primitiveElementHouseBound (discr K).natAbs))
          (primitiveElementHouseBound (discr K).natAbs) ∧
        ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
          ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  obtain ⟨θ, hθ, hProdAux12⟩ := exists_integral_generator_house_le3 (K := K)
  have hB : 1 ≤ primitiveElementHouseBound (discr K).natAbs := by
    rw [primitiveElementHouseBound, Real.one_le_sqrt]
    nlinarith [sq_nonneg (NumberField.hermiteTheorem.boundOfDiscBdd (discr K).natAbs : ℝ)]
  exact ⟨θ, hθ, hProdAux12, exists_small_prime_avoiding_exponent θ hθ hB hProdAux12 hS hSGeOne hsum⟩
