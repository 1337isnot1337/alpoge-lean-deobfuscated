import P.Arithmetic.R.RationalPolynomialBijectionReductions

/-!
# Small powers and nonvanishing subsums in the Fueter–Pólya reduction

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M15143`, lines 8–65.
The import is the reading edition of the original `P.M89084`; its
`PrimitiveSumRadicalBound` is the input to the next stage, not to these four lemmas.

A factor of three changes the 3-adic valuation by one, so it cannot turn one
nonzero `n`th power into another when `n ≥ 2`. For the subsum step we use the
sum on the complementary set of indices, rather than enumerate all subsets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FueterPolyaTeaching

-- Project 03 · P.M15143 · lines 8–14 · w697995 · adapted
/-- An odd power fixes each integer in `[-1, 1]`. -/
theorem oddPowerFixesSmallInteger {n : ℕ} (hOdd : Odd n) {x : ℤ} (hSmall : |x| ≤ 1) :
    x ^ n = x := by
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hSmall
  have hExponentNonzero : n ≠ 0 := hOdd.pos.ne'
  interval_cases x
  · exact hOdd.neg_one_pow
  · exact zero_pow hExponentNonzero
  · exact one_pow n

-- Project 03 · P.M15143 · lines 16–28 · w180286 · adapted
/-- An equality `x ^ n = 3 * y ^ n` with `n ≥ 2` forces `y = 0`. -/
theorem rightBaseZeroOfPowerEqThreeMulPower {n : ℕ} (hExponent : 2 ≤ n) {x y : ℤ}
    (hPowers : x ^ n = 3 * y ^ n) : y = 0 := by
  by_contra hRightNonzero
  have hAbsolutePowers : x.natAbs ^ n = 3 * y.natAbs ^ n := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hPowers
  have hRightPowerNonzero : y.natAbs ^ n ≠ 0 :=
    pow_ne_zero n (Int.natAbs_ne_zero.mpr hRightNonzero)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hValuations : n * padicValNat 3 x.natAbs = 1 + n * padicValNat 3 y.natAbs := by
    have hEqual := congrArg (padicValNat 3) hAbsolutePowers
    rwa [padicValNat.pow, padicValNat.mul (show (3 : ℕ) ≠ 0 by norm_num) hRightPowerNonzero,
      padicValNat.pow, padicValNat_self] at hEqual
  have hOneLtExponent : 1 < n := by omega
  -- The left side has residue 0 modulo n; the right side has residue 1.
  have hRemainders : (0 : ℕ) = 1 := by
    simpa only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hOneLtExponent]
      using congrArg (· % n) hValuations
  exact Nat.zero_ne_one hRemainders

-- Project 03 · P.M15143 · lines 30–45 and 47–65 · adapted shared steps
private theorem complementOfVanishingSubsum {r : ℕ} (terms : Fin r → ℤ)
    (hTotal : ∑ i, terms i = 0) {selected : Finset (Fin r)} (hProper : selected ≠ Finset.univ)
    (hSelectedSum : ∑ i ∈ selected, terms i = 0) :
    (Finset.univ \ selected).Nonempty ∧
      (∑ i ∈ (Finset.univ \ selected), terms i) = 0 ∧
      (Finset.univ \ selected).card + selected.card = r := by
  have hSubset : selected ⊆ Finset.univ := Finset.subset_univ _
  have hComplementNonempty : (Finset.univ \ selected).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hUnivSubset
    exact hProper (Finset.Subset.antisymm hSubset hUnivSubset)
  have hComplementSum : (∑ i ∈ (Finset.univ \ selected), terms i) = 0 := by
    have hSplit :
        (∑ i ∈ (Finset.univ \ selected), terms i) + (∑ i ∈ selected, terms i) = ∑ i, terms i :=
      Finset.sum_sdiff hSubset
    simpa only [hSelectedSum, add_zero, hTotal] using hSplit
  have hSplitCardinality : (Finset.univ \ selected).card + selected.card = r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card hSubset
  exact ⟨hComplementNonempty, hComplementSum, hSplitCardinality⟩

private theorem twoLeCardOfVanishingSubsum {r : ℕ} (terms : Fin r → ℤ)
    (hTermNonzero : ∀ i, terms i ≠ 0) {selected : Finset (Fin r)}
    (hNonempty : selected.Nonempty) (hSelectedSum : ∑ i ∈ selected, terms i = 0) :
    2 ≤ selected.card := by
  by_contra hTooSmall
  have hPositive := hNonempty.card_pos
  have hSingleton : selected.card = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hSingleton
  exact hTermNonzero i (by simpa only [Finset.sum_singleton] using hSelectedSum)

-- Project 03 · P.M15143 · lines 30–45 · w915860 · adapted
/-- Three nonzero integers summing to zero have no vanishing proper nonempty subsum. -/
theorem threeTermSubsumNonzero (terms : Fin 3 → ℤ) (hTotal : ∑ i, terms i = 0)
    (hTermNonzero : ∀ i, terms i ≠ 0) :
    ∀ selected : Finset (Fin 3), selected.Nonempty → selected ≠ Finset.univ →
      ∑ i ∈ selected, terms i ≠ 0 := by
  intro selected hNonempty hProper hSelectedSum
  obtain ⟨hComplementNonempty, hComplementSum, hSplitCardinality⟩ :=
    complementOfVanishingSubsum terms hTotal hProper hSelectedSum
  have hSelectedAtLeastTwo := twoLeCardOfVanishingSubsum terms hTermNonzero hNonempty hSelectedSum
  have hComplementAtLeastTwo :=
    twoLeCardOfVanishingSubsum terms hTermNonzero hComplementNonempty hComplementSum
  -- Two nonempty vanishing subsums would require at least four terms.
  omega

-- Project 03 · P.M15143 · lines 47–65 · adapted pair check
private theorem pairContainingFirstHasNonzeroSum (terms : Fin 4 → ℤ)
    (hPair01 : terms 0 + terms 1 ≠ 0) (hPair02 : terms 0 + terms 2 ≠ 0)
    (hPair03 : terms 0 + terms 3 ≠ 0) {selected : Finset (Fin 4)}
    (hPairSize : selected.card = 2) (hFirstSelected : 0 ∈ selected) :
    ∑ i ∈ selected, terms i ≠ 0 := by
  have hOneOtherIndex : (selected.erase 0).card = 1 := by
    rw [Finset.card_erase_of_mem hFirstSelected, hPairSize]
  obtain ⟨other, hOther⟩ := Finset.card_eq_one.mp hOneOtherIndex
  have hOtherNonzero : other ≠ 0 := by
    intro hEq
    subst other
    have hZeroInErase : (0 : Fin 4) ∈ selected.erase 0 := by
      rw [hOther]
      exact Finset.mem_singleton_self _
    exact Finset.notMem_erase 0 selected hZeroInErase
  have hPairSum : terms 0 + terms other = ∑ i ∈ selected, terms i := by
    simpa only [hOther, Finset.sum_singleton] using Finset.add_sum_erase selected terms hFirstSelected
  rw [← hPairSum]
  fin_cases other
  · exact (hOtherNonzero rfl).elim
  · exact hPair01
  · exact hPair02
  · exact hPair03

-- Project 03 · P.M15143 · lines 47–65 · w372530 · adapted
/-- For four terms, it suffices to check the three pairs containing the first term. -/
theorem fourTermSubsumNonzero (terms : Fin 4 → ℤ) (hTotal : ∑ i, terms i = 0)
    (hTermNonzero : ∀ i, terms i ≠ 0)
    (hPair01 : terms 0 + terms 1 ≠ 0) (hPair02 : terms 0 + terms 2 ≠ 0)
    (hPair03 : terms 0 + terms 3 ≠ 0) :
    ∀ selected : Finset (Fin 4), selected.Nonempty → selected ≠ Finset.univ →
      ∑ i ∈ selected, terms i ≠ 0 := by
  intro selected hNonempty hProper hSelectedSum
  obtain ⟨hComplementNonempty, hComplementSum, hSplitCardinality⟩ :=
    complementOfVanishingSubsum terms hTotal hProper hSelectedSum
  have hSelectedAtLeastTwo := twoLeCardOfVanishingSubsum terms hTermNonzero hNonempty hSelectedSum
  have hComplementAtLeastTwo :=
    twoLeCardOfVanishingSubsum terms hTermNonzero hComplementNonempty hComplementSum
  -- Both sides are pairs. Exactly the side containing 0 is covered by hPair01–03.
  by_cases hFirstSelected : (0 : Fin 4) ∈ selected
  · have hPairSize : selected.card = 2 := by omega
    exact pairContainingFirstHasNonzeroSum terms hPair01 hPair02 hPair03
      hPairSize hFirstSelected hSelectedSum
  · have hPairSize : (Finset.univ \ selected).card = 2 := by omega
    have hFirstInComplement : (0 : Fin 4) ∈ Finset.univ \ selected :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hFirstSelected⟩
    exact pairContainingFirstHasNonzeroSum terms hPair01 hPair02 hPair03
      hPairSize hFirstInComplement hComplementSum

end FueterPolyaTeaching
