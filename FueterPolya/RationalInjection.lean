import FueterPolya.CollisionCases

/-!
# From a primitive integer collision to rational injectivity

The map on pairs is `(x,y) ↦ x^n + 3*y^n`. Multiplying both coordinates
by the same factor multiplies this value by the factor's `n`th power.
The proof uses this identity twice, in opposite directions.

* For an integer collision, factor out the gcd of the four coordinates.
  Unless all four coordinates are zero, cancel the gcd's power and apply
  the primitive collision theorem to the normalized coordinates. This is
  the gcd of the *coordinates*, not the later gcd of the weighted powers.
* For a rational collision, let `D` be the product of the four denominators.
  Scaling by `D` gives two integer pairs. After integer uniqueness,
  cancel `D` in the two coordinate equalities.

The input is `PrimitiveSumRadicalBound A`: for primitive three- or
four-term integer zero sums with no nonempty proper zero subsum, each
absolute term is at most `exp A * rad(|product|)^4`. The output is
injectivity for **odd** `n > 24 + 2*A`. This passage does not supply the
radical bound or specialize it to the published tower cutoff.

Source: Alpöge, Anonymous and Claude, project-03, P.M15143, lines 302–360.
All three source theorem types are retained; the shared scaling identity
and tuple-normalization lemmas are private factorizations of the proof.
The primitive collision theorem (source lines 205–300) is proved in the preceding teaching module.
-/

namespace FueterPolyaTeaching

open ArithmeticCore.Deduction2.RationalValues2

/-- The two summands have the same total degree. This works over both
`ℤ` and `ℚ` without any assumption that the scale is nonzero. -/
private theorem weightedPowerSumScale {R : Type*} [CommSemiring R]
    (n : ℕ) (x y scale : R) :
    (x * scale) ^ n + 3 * (y * scale) ^ n = (x ^ n + 3 * y ^ n) * scale ^ n := by
  rw [mul_pow, mul_pow]
  ring

-- Project 03 · P.M15143 · lines 307–317 · adapted
private theorem normalizeNonzeroTuple (coordinates : Fin 4 → ℤ)
    (notAllZero : ¬ ∀ i, coordinates i = 0) :
    ∃ (gcd : ℤ) (normalized : Fin 4 → ℤ), gcd ≠ 0 ∧
      (∀ i, coordinates i = normalized i * gcd) ∧ Finset.univ.gcd normalized = 1 := by
  obtain ⟨normalized, factorization, normalizedGcd⟩ :=
    Finset.extract_gcd (s := Finset.univ) coordinates Finset.univ_nonempty
  let gcd : ℤ := Finset.univ.gcd coordinates
  have factored (i : Fin 4) : coordinates i = normalized i * gcd :=
    (factorization i (Finset.mem_univ i)).trans (mul_comm gcd (normalized i))
  have gcdNonzero : gcd ≠ 0 := by
    intro gcdZero
    apply notAllZero
    intro i
    rw [factored i, gcdZero, mul_zero]
  exact ⟨gcd, normalized, gcdNonzero, factored, normalizedGcd⟩

-- Project 03 · P.M15143 · lines 321–329 · adapted
private theorem noCommonPrimeOfGcdOne {coordinates : Fin 4 → ℤ}
    (gcdOne : Finset.univ.gcd coordinates = 1) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ coordinates 0 → (p : ℤ) ∣ coordinates 1 →
      (p : ℤ) ∣ coordinates 2 → (p : ℤ) ∣ coordinates 3 → False := by
  intro p prime dividesFirst dividesSecond dividesThird dividesFourth
  have dividesEveryCoordinate (i : Fin 4) : (p : ℤ) ∣ coordinates i := by
    fin_cases i
    exacts [dividesFirst, dividesSecond, dividesThird, dividesFourth]
  have dividesGcd : (p : ℤ) ∣ Finset.univ.gcd coordinates :=
    Finset.dvd_gcd fun i _ => dividesEveryCoordinate i
  have dividesOne : (p : ℤ) ∣ 1 := by simpa only [gcdOne] using dividesGcd
  exact prime.not_dvd_one (by exact_mod_cast dividesOne)

-- Project 03 · P.M15143 · lines 302–331 · adapted
/-- Remove the common gcd before invoking the primitive integer result. -/
theorem integerPowerPairUniqueOfRadicalBound {A n : ℕ}
    (radicalBound : PrimitiveSumRadicalBound A) (beyondThreshold : 24 + 2 * A < n)
    (oddPower : Odd n) {a b c e : ℤ}
    (collision : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n) : a = c ∧ b = e := by
  by_cases allZero : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := allZero
    exact ⟨rfl, rfl⟩
  let coordinates : Fin 4 → ℤ := ![a, b, c, e]
  have notAllZero : ¬ ∀ i, coordinates i = 0 := by
    intro zeroEntries
    exact allZero ⟨by simpa [coordinates] using zeroEntries 0,
      by simpa [coordinates] using zeroEntries 1, by simpa [coordinates] using zeroEntries 2,
      by simpa [coordinates] using zeroEntries 3⟩
  obtain ⟨gcd, z, gcdNonzero, factored, gcdOne⟩ :=
    normalizeNonzeroTuple coordinates notAllZero
  have firstFactored : a = z 0 * gcd := by simpa [coordinates] using factored 0
  have secondFactored : b = z 1 * gcd := by simpa [coordinates] using factored 1
  have thirdFactored : c = z 2 * gcd := by simpa [coordinates] using factored 2
  have fourthFactored : e = z 3 * gcd := by simpa [coordinates] using factored 3
  -- The original equality has the same factor on both sides.
  have scaledCollision :
      (z 0 ^ n + 3 * z 1 ^ n) * gcd ^ n = (z 2 ^ n + 3 * z 3 ^ n) * gcd ^ n := by
    simpa only [firstFactored, secondFactored, thirdFactored, fourthFactored, weightedPowerSumScale]
      using collision
  have primitiveCollision : z 0 ^ n + 3 * z 1 ^ n = z 2 ^ n + 3 * z 3 ^ n :=
    mul_right_cancel₀ (pow_ne_zero n gcdNonzero) scaledCollision
  obtain ⟨sameFirst, sameSecond⟩ := primitivePowerPairIsUnique radicalBound beyondThreshold
    oddPower primitiveCollision (noCommonPrimeOfGcdOne gcdOne)
  exact ⟨by rw [firstFactored, thirdFactored, sameFirst],
    by rw [secondFactored, fourthFactored, sameSecond]⟩

-- Project 03 · P.M15143 · lines 333–338 · adapted
/-- The clearing integer is the numerator times the quotient of the scale
by the denominator. -/
theorem existsIntegerAfterClearingDenominator (q : ℚ) {scale : ℤ}
    (denominatorDivides : (q.den : ℤ) ∣ scale) : ∃ k : ℤ, (k : ℚ) = q * scale := by
  obtain ⟨quotient, rfl⟩ := denominatorDivides
  refine ⟨q.num * quotient, ?_⟩
  calc
    ((q.num * quotient : ℤ) : ℚ) = (q.num : ℚ) * (quotient : ℚ) := by
      simp only [Int.cast_mul]
    _ = (q * (q.den : ℚ)) * (quotient : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = q * (((q.den : ℤ) * quotient : ℤ) : ℚ) := by push_cast; ring

-- Project 03 · P.M15143 · lines 340–360 · adapted
/-- One nonzero scale clears both pairs at once. The threshold and
oddness are exactly those of the source implication. -/
theorem rationalPowerPairInjectiveOfRadicalBound : RadicalToPowerInjectivity := by
  rintro A radicalBound n oddPower beyondThreshold ⟨u, v⟩ ⟨u', v'⟩ collision
  change u ^ n + 3 * v ^ n = u' ^ n + 3 * v' ^ n at collision
  let coordinates : Fin 4 → ℚ := ![u, v, u', v']
  let denominators (i : Fin 4) : ℤ := (coordinates i).den
  let D : ℤ := ∏ i : Fin 4, denominators i
  have scaleNonzeroInt : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change ((coordinates i).den : ℤ) ≠ 0
    exact_mod_cast (coordinates i).den_nz
  have scaleNonzero : (D : ℚ) ≠ 0 := by exact_mod_cast scaleNonzeroInt
  -- The product contains each coordinate's denominator as one factor.
  have clearsEveryCoordinate (i : Fin 4) : ∃ k : ℤ, (k : ℚ) = coordinates i * D :=
    existsIntegerAfterClearingDenominator (coordinates i)
      (Finset.dvd_prod_of_mem denominators (Finset.mem_univ i))
  choose cleared clearedSpec using clearsEveryCoordinate
  have firstCleared : (cleared 0 : ℚ) = u * D := by simpa [coordinates] using clearedSpec 0
  have secondCleared : (cleared 1 : ℚ) = v * D := by simpa [coordinates] using clearedSpec 1
  have thirdCleared : (cleared 2 : ℚ) = u' * D := by simpa [coordinates] using clearedSpec 2
  have fourthCleared : (cleared 3 : ℚ) = v' * D := by simpa [coordinates] using clearedSpec 3
  have scaledCollision :
      (cleared 0 : ℚ) ^ n + 3 * (cleared 1 : ℚ) ^ n =
        (cleared 2 : ℚ) ^ n + 3 * (cleared 3 : ℚ) ^ n := by
    rw [firstCleared, secondCleared, thirdCleared, fourthCleared,
      weightedPowerSumScale, weightedPowerSumScale, collision]
  have integerCollision : cleared 0 ^ n + 3 * cleared 1 ^ n =
      cleared 2 ^ n + 3 * cleared 3 ^ n := by
    exact_mod_cast scaledCollision
  obtain ⟨sameFirst, sameSecond⟩ :=
    integerPowerPairUniqueOfRadicalBound radicalBound beyondThreshold oddPower integerCollision
  have sameScaledFirst : u * (D : ℚ) = u' * D := by
    rw [← firstCleared, ← thirdCleared, sameFirst]
  have sameScaledSecond : v * (D : ℚ) = v' * D := by
    rw [← secondCleared, ← fourthCleared, sameSecond]
  exact Prod.ext (mul_right_cancel₀ scaleNonzero sameScaledFirst)
    (mul_right_cancel₀ scaleNonzero sameScaledSecond)

end FueterPolyaTeaching
