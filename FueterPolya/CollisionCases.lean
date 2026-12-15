import FueterPolya.Valuations
import FueterPolya.PrimitiveBound

/-!
# Ruling out a primitive collision of weighted odd powers

Suppose `a^n + 3*b^n = c^n + 3*e^n` and no prime divides all four
coordinates. The odd power is injective, so equality of one coordinate
forces equality of the other. For four nonzero coordinates, injectivity of odd powers
rules out cancellation of `a^n` with `-c^n` when `a ≠ c`. The valuation
argument rules out cancellation with either `3*b^n` or `-3*e^n`.
If one coordinate is zero and the pairs differ, the other three are
nonzero. The same three-term argument handles all four omissions.

The imported radical estimate puts every coordinate in `{-1, 0, 1}`.
Odd powers fix these values, so `a - c = 3 * (e - b)`. Since `a - c`
lies between `-2` and `2`, it must be zero.

Source: published archive, project-03, P.M15143.
These are the two theorems at lines 205–209 and 211–300. The adaptation
factors the common triple certificate and the zero-value obstruction;
both original theorem types are retained. The reversible reading is
`Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean`.
The valuation and subsum lemmas (lines 8–65) and the general radical-bound
argument (67–203) are proved in the two preceding teaching modules. Dividing by the coordinate gcd and
clearing rational denominators (302 onward) are outside this passage.
-/

namespace FueterPolyaTeaching

open ArithmeticCore.Deduction2.RationalValues2

-- Project 03 · P.M15143 · lines 205–209 · adapted
/-- For a primitive zero sum of three nonzero weighted powers with weights dividing 3,
the radical bound and `24 + 2 * A < n` imply that each base has absolute value at most one. -/
theorem threeSurvivingPowersHaveAbsLeOne {A n : ℕ}
    (radicalBound : PrimitiveSumRadicalBound A) (exponentLarge : 24 + 2 * A < n)
    (bases weights : Fin 3 → ℤ)
    (weightsDivideThree : ∀ i, weights i ∣ 3) (weightsNonzero : ∀ i, weights i ≠ 0)
    (basesNonzero : ∀ i, bases i ≠ 0) (sumZero : ∑ i, weights i * bases i ^ n = 0)
    (noCommonPrime : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ bases i) → False) :
    ∀ i, |bases i| ≤ 1 := by
  have weightedTermNonzero (i : Fin 3) : weights i * bases i ^ n ≠ 0 :=
    mul_ne_zero (weightsNonzero i) (pow_ne_zero n (basesNonzero i))
  have noProperZeroSubsum :=
    threeTermSubsumNonzero (fun i => weights i * bases i ^ n) sumZero weightedTermNonzero
  exact primitiveWeightedPowerSumAbsLeOne radicalBound exponentLarge (Or.inl rfl) bases weights
    weightsDivideThree weightsNonzero basesNonzero sumZero noProperZeroSubsum noCommonPrime

-- Project 03 · P.M15143 · lines 211–300 · adapted
/-- Equality of weighted odd powers for a primitive integer quadruple forces
equality of both input coordinates, under the given radical bound. -/
theorem primitivePowerPairIsUnique {A n : ℕ}
    (radicalBound : PrimitiveSumRadicalBound A) (exponentLarge : 24 + 2 * A < n)
    (oddExponent : Odd n) {a b c e : ℤ}
    (collision : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n)
    (primitive : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b →
      (p : ℤ) ∣ c → (p : ℤ) ∣ e → False) :
    a = c ∧ b = e := by
  have injectivePower : Function.Injective (fun t : ℤ => t ^ n) :=
    oddExponent.strictMono_pow.injective
  have exponentAtLeastTwo : 2 ≤ n := by omega
  have exponentNonzero : n ≠ 0 := by omega
  have zeroPower : (0 : ℤ) ^ n = 0 := zero_pow exponentNonzero

  rcases eq_or_ne a c with sameFirst | differentFirst
  · have sameSecondPower : b ^ n = e ^ n := by
      rw [sameFirst] at collision
      linarith only [collision]
    exact ⟨sameFirst, injectivePower sameSecondPower⟩
  rcases eq_or_ne b e with sameSecond | differentSecond
  · have sameFirstPower : a ^ n = c ^ n := by
      rw [sameSecond] at collision
      linarith only [collision]
    exact ⟨injectivePower sameFirstPower, sameSecond⟩

  -- The only way a complete weighted pair has value zero is if both entries
  -- are zero: move the weighted term across using oddness, then use its valuation.
  have coordinatesZeroOfValueZero {x y : ℤ} (valueZero : x ^ n + 3 * y ^ n = 0) :
      x = 0 ∧ y = 0 := by
    have negatedPowerEquation : x ^ n = 3 * (-y) ^ n := by
      rw [oddExponent.neg_pow]
      linarith only [valueZero]
    have yZero : y = 0 := neg_eq_zero.mp
      (rightBaseZeroOfPowerEqThreeMulPower exponentAtLeastTwo negatedPowerEquation)
    have xPowerZero : x ^ n = 0 := by simpa [yZero, zeroPower] using valueZero
    exact ⟨(pow_eq_zero_iff exponentNonzero).mp xPowerZero, yZero⟩
  have commonValueNonzero : a ^ n + 3 * b ^ n ≠ 0 := by
    intro leftZero
    have aZero := (coordinatesZeroOfValueZero leftZero).1
    have cZero := (coordinatesZeroOfValueZero (collision.symm.trans leftZero)).1
    exact differentFirst (aZero.trans cZero.symm)
  have differentFirstPowers : a ^ n ≠ c ^ n := fun equal => differentFirst (injectivePower equal)
  have crossPairNonzero : a ^ n ≠ 3 * e ^ n := by
    intro crossEquality
    have eZero : e = 0 := rightBaseZeroOfPowerEqThreeMulPower exponentAtLeastTwo crossEquality
    have aPowerZero : a ^ n = 0 := by simpa [eZero, zeroPower] using crossEquality
    have otherCrossEquality : c ^ n = 3 * b ^ n := by
      rw [eZero, zeroPower] at collision
      linarith only [aPowerZero, collision]
    have bZero : b = 0 := rightBaseZeroOfPowerEqThreeMulPower exponentAtLeastTwo otherCrossEquality
    have cPowerZero : c ^ n = 0 := by simpa [bZero, zeroPower] using otherCrossEquality
    exact differentFirstPowers (aPowerZero.trans cPowerZero.symm)

  -- A single certificate handles each of the four possible zero coordinates.
  -- We reindex the survivors and allow the omitted coordinate to be divisible
  -- by every prime, so primitivity descends to the triple.
  have boundThree (x y z : ℤ) (weights : Fin 3 → ℤ)
      (xNonzero : x ≠ 0) (yNonzero : y ≠ 0) (zNonzero : z ≠ 0)
      (weightsDivideThree : ∀ i, weights i ∣ 3) (weightsNonzero : ∀ i, weights i ≠ 0)
      (weightedZero : weights 0 * x ^ n + weights 1 * y ^ n + weights 2 * z ^ n = 0)
      (primitiveTriple : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ z → False) :
      |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 := by
    let bases : Fin 3 → ℤ := ![x, y, z]
    have basesNonzero : ∀ i, bases i ≠ 0 := by
      intro i
      fin_cases i <;> simp [bases, xNonzero, yNonzero, zNonzero]
    have sumZero : ∑ i, weights i * bases i ^ n = 0 := by
      simpa [bases, Fin.sum_univ_three] using weightedZero
    have noCommonPrime (p : ℕ) (prime : p.Prime) (dividesAll : ∀ i, (p : ℤ) ∣ bases i) :
        False :=
      primitiveTriple p prime (by simpa [bases] using dividesAll 0)
        (by simpa [bases] using dividesAll 1) (by simpa [bases] using dividesAll 2)
    have bounds := threeSurvivingPowersHaveAbsLeOne radicalBound exponentLarge bases weights
      weightsDivideThree weightsNonzero basesNonzero sumZero noCommonPrime
    exact ⟨by simpa [bases] using bounds 0, by simpa [bases] using bounds 1,
      by simpa [bases] using bounds 2⟩

  have coordinateBounds : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ |e| ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | aNonzero
    · have bNonzero : b ≠ 0 := by
        intro bZero
        exact commonValueNonzero (by simp [bZero, zeroPower])
      have cNonzero : c ≠ 0 := fun cZero => differentFirst cZero.symm
      have eNonzero : e ≠ 0 := by
        intro eZero
        exact crossPairNonzero (by simp [eZero, zeroPower])
      obtain ⟨bBound, cBound, eBound⟩ := boundThree b c e ![3, -1, -3]
        bNonzero cNonzero eNonzero
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (by simp; linarith only [collision, zeroPower])
        (fun p prime dividesB dividesC dividesE =>
          primitive p prime (dvd_zero _) dividesB dividesC dividesE)
      exact ⟨by simp, bBound, cBound, eBound⟩
    rcases eq_or_ne b 0 with rfl | bNonzero
    · have cNonzero : c ≠ 0 := by
        intro cZero
        exact crossPairNonzero (by simpa [cZero, zeroPower] using collision)
      have eNonzero : e ≠ 0 := fun eZero => differentSecond eZero.symm
      obtain ⟨aBound, cBound, eBound⟩ := boundThree a c e ![1, -1, -3]
        aNonzero cNonzero eNonzero
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (by simp; linarith only [collision, zeroPower])
        (fun p prime dividesA dividesC dividesE =>
          primitive p prime dividesA (dvd_zero _) dividesC dividesE)
      exact ⟨aBound, by simp, cBound, eBound⟩
    rcases eq_or_ne c 0 with rfl | cNonzero
    · have eNonzero : e ≠ 0 := by
        intro eZero
        exact commonValueNonzero (by simpa [eZero, zeroPower] using collision)
      obtain ⟨aBound, bBound, eBound⟩ := boundThree a b e ![1, 3, -3]
        aNonzero bNonzero eNonzero
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (by simp; linarith only [collision, zeroPower])
        (fun p prime dividesA dividesB dividesE =>
          primitive p prime dividesA dividesB (dvd_zero _) dividesE)
      exact ⟨aBound, bBound, by simp, eBound⟩
    rcases eq_or_ne e 0 with rfl | eNonzero
    · obtain ⟨aBound, bBound, cBound⟩ := boundThree a b c ![1, 3, -1]
        aNonzero bNonzero cNonzero
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (by simp; linarith only [collision, zeroPower])
        (fun p prime dividesA dividesB dividesC =>
          primitive p prime dividesA dividesB dividesC (dvd_zero _))
      exact ⟨aBound, bBound, cBound, by simp⟩

    -- If no coordinate is omitted, check the three pairs containing the
    -- first term. Their complements cover the other three pairs.
    let bases : Fin 4 → ℤ := ![a, b, c, e]
    let weights : Fin 4 → ℤ := ![1, 3, -1, -3]
    let term (i : Fin 4) : ℤ := weights i * bases i ^ n
    have basesNonzero : ∀ i, bases i ≠ 0 := by
      intro i
      fin_cases i <;> simp [bases, aNonzero, bNonzero, cNonzero, eNonzero]
    have weightsNonzero : ∀ i, weights i ≠ 0 := by
      intro i
      fin_cases i <;> simp [weights]
    have termNonzero (i : Fin 4) : term i ≠ 0 :=
      mul_ne_zero (weightsNonzero i) (pow_ne_zero n (basesNonzero i))
    have sumZero : ∑ i, term i = 0 := by
      simp [term, bases, weights, Fin.sum_univ_four]
      linarith only [collision]
    have noProperZeroSubsum := fourTermSubsumNonzero term sumZero termNonzero
      (by simpa [term, bases, weights] using commonValueNonzero)
      (by
        intro cancels
        apply differentFirstPowers
        simp [term, bases, weights] at cancels
        linarith only [cancels])
      (by
        intro cancels
        apply crossPairNonzero
        simp [term, bases, weights] at cancels
        linarith only [cancels])
    have noCommonPrime (p : ℕ) (prime : p.Prime) (dividesAll : ∀ i, (p : ℤ) ∣ bases i) :
        False :=
      primitive p prime (by simpa [bases] using dividesAll 0) (by simpa [bases] using dividesAll 1)
        (by simpa [bases] using dividesAll 2) (by simpa [bases] using dividesAll 3)
    have bounds := primitiveWeightedPowerSumAbsLeOne radicalBound exponentLarge (Or.inr rfl)
      bases weights (fun i => by fin_cases i <;> simp [weights]) weightsNonzero
      basesNonzero sumZero noProperZeroSubsum noCommonPrime
    exact ⟨by simpa [bases] using bounds 0, by simpa [bases] using bounds 1,
      by simpa [bases] using bounds 2, by simpa [bases] using bounds 3⟩

  -- Odd powers now act as the identity. The first-coordinate difference
  -- is both a multiple of three and an integer between -2 and 2.
  obtain ⟨aBound, bBound, cBound, eBound⟩ := coordinateBounds
  have linearCollision : a + 3 * b = c + 3 * e := by
    simpa only [oddPowerFixesSmallInteger oddExponent aBound,
      oddPowerFixesSmallInteger oddExponent bBound,
      oddPowerFixesSmallInteger oddExponent cBound,
      oddPowerFixesSmallInteger oddExponent eBound] using collision
  have differenceIsMultipleOfThree : a - c = 3 * (e - b) := by
    linarith only [linearCollision]
  obtain ⟨aLower, aUpper⟩ := abs_le.mp aBound
  obtain ⟨cLower, cUpper⟩ := abs_le.mp cBound
  have differenceZero : a - c = 0 := by omega
  exact (differentFirst (sub_eq_zero.mp differenceZero)).elim

end FueterPolyaTeaching
