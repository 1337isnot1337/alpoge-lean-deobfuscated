import P.Arithmetic.R.RationalPolynomialBijectionReductions

/-!
# A primitive weighted power sum has small bases

The radical estimate is an explicit premise. To apply it, divide the
weighted powers by their common gcd. This gcd is positive and divides 3;
the normalized summands have gcd 1 and still have no proper nonempty zero subsum.

If the largest absolute value M of the bases were at least 2, the primes
of the normalized product could only come from 3 and the original bases.
The radical is therefore at most 3 * M^4. The estimate gives an upper
bound of 243 * 4^A * M^16, whereas the power above the cutoff gives a
lower bound of 512 * 4^A * M^16.

Source · projects 03 and 05 · P.M15143 · lines 67–203. The teaching
theorem has the same type as `primitive_power_sum_abs_le_one`. It shares
the archive's `PrimitiveSumRadicalBound` predicate without proving it,
and does not call the original theorem. The subsum premise is explicit,
so no auxiliary three- or four-term subsum lemma is needed here.
-/

namespace FueterPolyaTeaching

open ArithmeticCore.Deduction2.RationalValues2

-- Project 03 · P.M15143 · lines 195–201 · adapted
private theorem lowerPowerFromCutoff {A exponent : ℕ} {M : ℝ}
    (aboveCutoff : 24 + 2 * A < exponent) (maximumAtLeastTwo : 2 ≤ M) :
    512 * (4 ^ A * M ^ 16) ≤ M ^ exponent := by
  have remainingExponent : 9 + 2 * A ≤ exponent - 16 := by omega
  have twoPowerLeMaximumPower : (2 : ℝ) ^ (9 + 2 * A) ≤ M ^ (exponent - 16) := by
    calc
      (2 : ℝ) ^ (9 + 2 * A) ≤ (2 : ℝ) ^ (exponent - 16) :=
        pow_le_pow_right₀ (by norm_num) remainingExponent
      _ ≤ M ^ (exponent - 16) :=
        pow_le_pow_left₀ (by norm_num) maximumAtLeastTwo _
  have twoPowerValue : (2 : ℝ) ^ (9 + 2 * A) = 512 * 4 ^ A := by
    rw [pow_add, pow_mul]
    norm_num
  calc
    512 * (4 ^ A * M ^ 16) = (2 : ℝ) ^ (9 + 2 * A) * M ^ 16 := by rw [twoPowerValue]; ring
    _ ≤ M ^ (exponent - 16) * M ^ 16 :=
      mul_le_mul_of_nonneg_right twoPowerLeMaximumPower (by positivity)
    _ = M ^ exponent := pow_sub_mul_pow M (by omega)

-- Project 03 · P.M15143 · lines 67–203 · adapted
theorem primitiveWeightedPowerSumAbsLeOne {A exponent termCount : ℕ}
    (radicalEstimate : PrimitiveSumRadicalBound A) (aboveCutoff : 24 + 2 * A < exponent)
    (threeOrFour : termCount = 3 ∨ termCount = 4) (bases weights : Fin termCount → ℤ)
    (weightDividesThree : ∀ i, weights i ∣ 3) (weightNonzero : ∀ i, weights i ≠ 0)
    (baseNonzero : ∀ i, bases i ≠ 0) (sumZero : ∑ i, weights i * bases i ^ exponent = 0)
    (noProperZeroSubsum : ∀ I : Finset (Fin termCount), I.Nonempty → I ≠ Finset.univ →
      ∑ i ∈ I, weights i * bases i ^ exponent ≠ 0)
    (noCommonPrime : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ bases i) → False) :
    ∀ i, |bases i| ≤ 1 := by
  have termCountLeFour : termCount ≤ 4 := by omega
  let firstIndex : Fin termCount := ⟨0, by omega⟩
  haveI : Nonempty (Fin termCount) := ⟨firstIndex⟩
  let unweighted (i : Fin termCount) : ℤ := bases i ^ exponent
  let weighted (i : Fin termCount) : ℤ := weights i * unweighted i

  -- Lines 74–89. A prime divisor of the gcd of the powers would divide every base.
  have unweightedGcdOne : Finset.univ.gcd unweighted = 1 := by
    let d := Finset.univ.gcd unweighted
    change d = 1
    have normalizedD : normalize d = d := Finset.normalize_gcd
    have nonnegativeD : 0 ≤ d := Int.nonneg_of_normalize_eq_self normalizedD
    by_contra gcdNotOne
    have absNotOne : d.natAbs ≠ 1 := by
      intro absIsOne
      apply gcdNotOne
      have castAbs := Int.natAbs_of_nonneg nonnegativeD
      rw [absIsOne] at castAbs
      exact_mod_cast castAbs.symm
    obtain ⟨p, primeP, primeDividesAbs⟩ := Nat.exists_prime_and_dvd absNotOne
    apply noCommonPrime p primeP
    intro i
    have primeDividesD : (p : ℤ) ∣ d := Int.natCast_dvd.2 primeDividesAbs
    have dividesPower : d ∣ bases i ^ exponent :=
      Finset.gcd_dvd (f := unweighted) (Finset.mem_univ i)
    exact (Nat.prime_iff_prime_int.1 primeP).dvd_of_dvd_pow (primeDividesD.trans dividesPower)

  -- Lines 90–107. The weights may introduce a gcd, but only a divisor of 3.
  let g := Finset.univ.gcd weighted
  have gcdDividesTerm (i : Fin termCount) : g ∣ weighted i :=
    Finset.gcd_dvd (f := weighted) (Finset.mem_univ i)
  have gcdDividesThree : g ∣ 3 := by
    have gcdAfterScaling : Finset.univ.gcd (fun i => 3 * unweighted i) = 3 := by
      rw [Finset.gcd_mul_left, unweightedGcdOne, mul_one, Int.normalize_of_nonneg (by norm_num)]
    rw [← gcdAfterScaling]
    refine Finset.dvd_gcd fun i _ => (gcdDividesTerm i).trans ?_
    exact mul_dvd_mul_right (weightDividesThree i) (unweighted i)
  have weightedNonzero (i : Fin termCount) : weighted i ≠ 0 :=
    mul_ne_zero (weightNonzero i) (pow_ne_zero _ (baseNonzero i))
  have gcdNonzero : g ≠ 0 := by
    intro gcdIsZero
    have dividesFirst := gcdDividesTerm firstIndex
    rw [gcdIsZero, zero_dvd_iff] at dividesFirst
    exact weightedNonzero firstIndex dividesFirst
  have gcdNormalized : normalize g = g := Finset.normalize_gcd
  have gcdPositive : 0 < g :=
    lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self gcdNormalized) (Ne.symm gcdNonzero)
  have gcdLeThree : g ≤ 3 := Int.le_of_dvd (by norm_num) gcdDividesThree

  -- Lines 108–128. Divide out the gcd and check all three hypotheses of the estimate.
  let primitiveTerm (i : Fin termCount) : ℤ := weighted i / g
  have factorTerm (i : Fin termCount) : weighted i = g * primitiveTerm i :=
    (Int.mul_ediv_cancel' (gcdDividesTerm i)).symm
  have factorSum (support : Finset (Fin termCount)) :
      g * ∑ i ∈ support, primitiveTerm i = ∑ i ∈ support, weighted i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (factorTerm i).symm
  have primitiveSumZero : ∑ i, primitiveTerm i = 0 :=
    (mul_eq_zero.mp ((factorSum Finset.univ).trans sumZero)).resolve_left gcdNonzero
  have primitiveSubsumNonzero (support : Finset (Fin termCount))
      (nonempty : support.Nonempty) (proper : support ≠ Finset.univ) :
      ∑ i ∈ support, primitiveTerm i ≠ 0 := by
    intro vanishes
    apply noProperZeroSubsum support nonempty proper
    change (∑ i ∈ support, weighted i) = 0
    rw [← factorSum support, vanishes, mul_zero]
  have primitiveGcdOne : Finset.univ.gcd primitiveTerm = 1 := by
    have factoredGcd : Finset.univ.gcd (fun i => g * primitiveTerm i) =
        normalize g * Finset.univ.gcd primitiveTerm := Finset.gcd_mul_left
    have weightedGcd : Finset.univ.gcd (fun i => g * primitiveTerm i) = g :=
      Finset.gcd_congr rfl fun i _ => (factorTerm i).symm
    rw [weightedGcd, gcdNormalized] at factoredGcd
    exact mul_left_cancel₀ gcdNonzero (factoredGcd.symm.trans (mul_one g).symm)

  -- Lines 129–140. Apply the estimate at a base of largest absolute value.
  obtain ⟨largest, maximum⟩ := Finite.exists_max fun i => |bases i|
  intro i
  refine (maximum i).trans ?_
  by_contra maximumExceedsOne
  have integerMaximumAtLeastTwo : (2 : ℤ) ≤ |bases largest| := by omega
  set M : ℝ := |(bases largest : ℝ)| with maximumDef
  have maximumAtLeastTwo : (2 : ℝ) ≤ M := by
    rw [maximumDef, ← Int.cast_abs]
    exact_mod_cast integerMaximumAtLeastTwo
  have maximumAtLeastOne : 1 ≤ M := by linarith
  have baseAbsLeMaximum (j : Fin termCount) : |(bases j : ℝ)| ≤ M := by
    rw [maximumDef, ← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast maximum j
  let primitiveProduct : ℤ := ∏ j, primitiveTerm j
  let baseProduct : ℤ := 3 * ∏ j, bases j
  let radical : ℝ := ∏ p ∈ primitiveProduct.natAbs.primeFactors, (p : ℝ)
  have primitiveTermBound : |(primitiveTerm largest : ℝ)| ≤ Real.exp A * radical ^ 4 :=
    radicalEstimate termCount primitiveTerm threeOrFour primitiveSumZero primitiveSubsumNonzero
      primitiveGcdOne largest

  -- Lines 141–170. Every prime of the normalized product comes from 3 or a base.
  have baseProductNonzero : baseProduct ≠ 0 :=
    mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j _ => baseNonzero j)
  have primitiveProductDividesWeightedProduct : primitiveProduct ∣ ∏ j, weighted j :=
    Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ⟨g, by rw [factorTerm j]; ring⟩
  have primeSupportIncluded :
      primitiveProduct.natAbs.primeFactors ⊆ baseProduct.natAbs.primeFactors := by
    intro p member
    rw [Nat.mem_primeFactors] at member ⊢
    obtain ⟨primeP, dividesNorm, _⟩ := member
    refine ⟨primeP, ?_, Int.natAbs_ne_zero.2 baseProductNonzero⟩
    have integerPrime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 primeP
    have dividesWeightedProduct : (p : ℤ) ∣ ∏ j, weighted j :=
      (Int.natCast_dvd.2 dividesNorm).trans primitiveProductDividesWeightedProduct
    obtain ⟨j, _, dividesWeightedTerm⟩ := integerPrime.exists_mem_finset_dvd dividesWeightedProduct
    apply Int.natCast_dvd.1
    change (p : ℤ) ∣ 3 * ∏ j, bases j
    have dividesWeightOrPower : (p : ℤ) ∣ weights j ∨ (p : ℤ) ∣ bases j ^ exponent :=
      integerPrime.dvd_or_dvd dividesWeightedTerm
    rcases dividesWeightOrPower with dividesWeight | dividesPower
    · exact (dividesWeight.trans (weightDividesThree j)).mul_right _
    · have dividesBase : (p : ℤ) ∣ bases j := integerPrime.dvd_of_dvd_pow dividesPower
      exact (dividesBase.trans (Finset.dvd_prod_of_mem bases (Finset.mem_univ j))).mul_left _
  have natRadicalBound : ∏ p ∈ primitiveProduct.natAbs.primeFactors, p ≤ baseProduct.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 baseProductNonzero)
      ((Finset.prod_dvd_prod_of_subset _ _ _ primeSupportIncluded).trans (Nat.prod_primeFactors_dvd _))
  have radicalBound : radical ≤ 3 * M ^ 4 := by
    calc
      radical = ((∏ p ∈ primitiveProduct.natAbs.primeFactors, p : ℕ) : ℝ) :=
        (Nat.cast_prod _ _).symm
      _ ≤ (baseProduct.natAbs : ℝ) := by exact_mod_cast natRadicalBound
      _ = 3 * ∏ j, |(bases j : ℝ)| := by
        change ((3 * ∏ j, bases j).natAbs : ℝ) = _
        rw [Nat.cast_natAbs]
        push_cast
        rw [abs_mul, Finset.abs_prod]
        norm_num
      _ ≤ 3 * ∏ _j : Fin termCount, M := by
        gcongr with j
        exact baseAbsLeMaximum j
      _ = 3 * M ^ termCount := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 3 * M ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ maximumAtLeastOne termCountLeFour) (by norm_num)

  -- Lines 171–194. Recover the largest power using |weight| ≥ 1 and gcd ≤ 3.
  have castTermFactor :
      (weights largest : ℝ) * (bases largest : ℝ) ^ exponent =
        (g : ℝ) * (primitiveTerm largest : ℝ) := by
    have factorAtLargest : weights largest * bases largest ^ exponent = g * primitiveTerm largest :=
      factorTerm largest
    exact_mod_cast factorAtLargest
  have absTermFactor :
      |(weights largest : ℝ)| * M ^ exponent = (g : ℝ) * |(primitiveTerm largest : ℝ)| := by
    rw [maximumDef, ← abs_pow, ← abs_mul, castTermFactor, abs_mul,
      abs_of_pos (by exact_mod_cast gcdPositive : (0 : ℝ) < g)]
  have weightAbsAtLeastOne : (1 : ℝ) ≤ |(weights largest : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (weightNonzero largest)
  have largestPowerBound : M ^ exponent ≤ 3 * |(primitiveTerm largest : ℝ)| := by
    have realGcdBound : (g : ℝ) ≤ 3 := by exact_mod_cast gcdLeThree
    calc
      M ^ exponent = 1 * M ^ exponent := (one_mul _).symm
      _ ≤ |(weights largest : ℝ)| * M ^ exponent :=
        mul_le_mul_of_nonneg_right weightAbsAtLeastOne (by positivity)
      _ = (g : ℝ) * |(primitiveTerm largest : ℝ)| := absTermFactor
      _ ≤ 3 * |(primitiveTerm largest : ℝ)| :=
        mul_le_mul_of_nonneg_right realGcdBound (abs_nonneg _)
  have expBound : Real.exp (A : ℝ) ≤ 4 ^ A := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) A
  have radicalNonnegative : 0 ≤ radical :=
    Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
  have coefficientUpperBound :
      |(primitiveTerm largest : ℝ)| ≤ Real.exp A * (3 * M ^ 4) ^ 4 :=
    primitiveTermBound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ radicalNonnegative radicalBound 4) (Real.exp_pos _).le)
  have upperPower : M ^ exponent ≤ 243 * (4 ^ A * M ^ 16) := by
    calc
      M ^ exponent ≤ 3 * |(primitiveTerm largest : ℝ)| := largestPowerBound
      _ ≤ 3 * (Real.exp A * (3 * M ^ 4) ^ 4) :=
        mul_le_mul_of_nonneg_left coefficientUpperBound (by norm_num)
      _ = 243 * (Real.exp A * M ^ 16) := by ring
      _ ≤ 243 * (4 ^ A * M ^ 16) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right expBound (by positivity)) (by norm_num)

  -- Lines 195–203. The same positive factor cannot satisfy both bounds.
  have lowerPower := lowerPowerFromCutoff aboveCutoff maximumAtLeastTwo
  have commonFactorPositive : 0 < (4 : ℝ) ^ A * M ^ 16 := by positivity
  linarith only [lowerPower, upperPower, commonFactorPositive]

end FueterPolyaTeaching
