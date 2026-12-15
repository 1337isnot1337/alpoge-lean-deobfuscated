import P.Roth.S.SkolemProblemSpecifications

/-!
# Compute a padded integer recurrence with a list window

The specification stores a state as a function on a finite index type
whose length is the order of the recurrence. To get a primitive-recursive
procedure on list inputs, instead store the state as a list, remove its
first entry, and append the recurrence's reversed dot product. The initial
window has exactly the coefficient count, padding missing entries by zero.

Integer arithmetic is reduced to primitive-recursive operations on pairs of
natural numbers. A pair (a, b) represents a - b. Addition adds the parts;
multiplication groups the two same-sign products against the two opposite-
sign products. Thus sums, window updates, and iteration reduce to certified
natural-number and list operations.

Source: [project-03 P.M65092, lines 10–180](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M65092.lean#L10-L180).
This proves evaluation computability, not periodicity or a bound on zeros.
-/

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2
open Encodable

section SignedArithmetic

-- Project 03 · P.M65092 · lines 10–12
private theorem integerSignEncodingAgrees (value : ℤ) :
    encode (Equiv.intEquivNatSumNat value) = encode value := by
  cases value <;> rfl

-- Project 03 · P.M65092 · lines 14–15
private theorem integerSignEncodingPrimrec : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun value => (integerSignEncodingAgrees value).symm)

-- Project 03 · P.M65092 · lines 17–20
private theorem integerSignDecodingPrimrec : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun signCode => by
    rw [← integerSignEncodingAgrees, Equiv.apply_symm_apply])

-- Project 03 · P.M65092 · lines 22–24
private def integerParts (value : ℤ) : ℕ × ℕ := (value.toNat, (-value).toNat)
private def integerOfParts (parts : ℕ × ℕ) : ℤ := (parts.1 : ℤ) - parts.2

-- Project 03 · P.M65092 · lines 26–32
private theorem integerPartsPrimrec : Primrec integerParts := by
  have nonnegativeParts : Primrec₂ (fun (_ : ℤ) (n : ℕ) => (n, 0)) :=
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
  have negativeParts : Primrec₂ (fun (_ : ℤ) (n : ℕ) => (0, n + 1)) :=
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂
  refine (Primrec.sumCasesOn integerSignEncodingPrimrec nonnegativeParts negativeParts).of_eq ?_
  intro value
  cases value with
  | ofNat n =>
    change (n, 0) = (n, (-(n : ℤ)).toNat)
    simp
  | negSucc n => rfl

-- Project 03 · P.M65092 · lines 34–52
private theorem integerOfPartsPrimrec : Primrec integerOfParts := by
  -- The negative code is one less than the unsigned magnitude.
  let signedCode : ℕ × ℕ → ℕ ⊕ ℕ := fun parts =>
    if parts.2 ≤ parts.1 then Sum.inl (parts.1 - parts.2)
    else Sum.inr (parts.2 - parts.1 - 1)
  have nonnegativeTest : PrimrecPred (fun parts : ℕ × ℕ => parts.2 ≤ parts.1) :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  have nonnegativeCode : Primrec (fun parts : ℕ × ℕ => (Sum.inl (parts.1 - parts.2) : ℕ ⊕ ℕ)) :=
    Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
  have negativeCode : Primrec (fun parts : ℕ × ℕ => (Sum.inr (parts.2 - parts.1 - 1) : ℕ ⊕ ℕ)) :=
    Primrec.sumInr.comp
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))
  have signedCodePrimrec : Primrec signedCode :=
    Primrec.ite nonnegativeTest nonnegativeCode negativeCode
  refine (integerSignDecodingPrimrec.comp signedCodePrimrec).of_eq ?_
  rintro ⟨positive, negative⟩
  change Equiv.intEquivNatSumNat.symm (signedCode (positive, negative)) = (positive : ℤ) - negative
  simp only [signedCode]
  split_ifs with nonnegative
  · change ((positive - negative : ℕ) : ℤ) = _
    push_cast [nonnegative]
    ring
  · change Int.negSucc (negative - positive - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ negative - positive by omega, show positive ≤ negative by omega]
    ring

-- Project 03 · P.M65092 · lines 54–65
private theorem integerAdditionPrimrec : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  let leftParts : ℤ × ℤ → ℕ × ℕ := fun operands => integerParts operands.1
  let rightParts : ℤ × ℤ → ℕ × ℕ := fun operands => integerParts operands.2
  have leftPartsPrimrec : Primrec leftParts := integerPartsPrimrec.comp Primrec.fst
  have rightPartsPrimrec : Primrec rightParts := integerPartsPrimrec.comp Primrec.snd
  have positiveSum : Primrec (fun operands => (leftParts operands).1 + (rightParts operands).1) :=
    Primrec.nat_add.comp (Primrec.fst.comp leftPartsPrimrec) (Primrec.fst.comp rightPartsPrimrec)
  have negativeSum : Primrec (fun operands => (leftParts operands).2 + (rightParts operands).2) :=
    Primrec.nat_add.comp (Primrec.snd.comp leftPartsPrimrec) (Primrec.snd.comp rightPartsPrimrec)
  refine (integerOfPartsPrimrec.comp (Primrec.pair positiveSum negativeSum)).of_eq ?_
  rintro ⟨lhs, rhs⟩
  have reconstructLeft := Int.toNat_sub_toNat_neg lhs
  have reconstructRight := Int.toNat_sub_toNat_neg rhs
  simp only [integerOfParts, integerParts, leftParts, rightParts]
  push_cast
  linear_combination reconstructLeft + reconstructRight

-- Project 03 · P.M65092 · lines 67–80
private theorem integerMultiplicationPrimrec : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let leftParts : ℤ × ℤ → ℕ × ℕ := fun operands => integerParts operands.1
  let rightParts : ℤ × ℤ → ℕ × ℕ := fun operands => integerParts operands.2
  have leftPartsPrimrec : Primrec leftParts := integerPartsPrimrec.comp Primrec.fst
  have rightPartsPrimrec : Primrec rightParts := integerPartsPrimrec.comp Primrec.snd
  have leftPositive := Primrec.fst.comp leftPartsPrimrec
  have leftNegative := Primrec.snd.comp leftPartsPrimrec
  have rightPositive := Primrec.fst.comp rightPartsPrimrec
  have rightNegative := Primrec.snd.comp rightPartsPrimrec
  have sameSignProducts : Primrec (fun operands => (leftParts operands).1 * (rightParts operands).1 +
      (leftParts operands).2 * (rightParts operands).2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp leftPositive rightPositive)
      (Primrec.nat_mul.comp leftNegative rightNegative)
  have oppositeSignProducts : Primrec (fun operands => (leftParts operands).1 * (rightParts operands).2 +
      (leftParts operands).2 * (rightParts operands).1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp leftPositive rightNegative)
      (Primrec.nat_mul.comp leftNegative rightPositive)
  refine (integerOfPartsPrimrec.comp (Primrec.pair sameSignProducts oppositeSignProducts)).of_eq ?_
  rintro ⟨lhs, rhs⟩
  have reconstructLeft := Int.toNat_sub_toNat_neg lhs
  have reconstructRight := Int.toNat_sub_toNat_neg rhs
  simp only [integerOfParts, integerParts, leftParts, rightParts]
  push_cast
  linear_combination ((rhs.toNat : ℤ) - ((-rhs).toNat : ℤ)) * reconstructLeft + lhs * reconstructRight

-- Project 03 · P.M65092 · lines 82–85
private theorem integerListSumPrimrec : Primrec (List.sum : List ℤ → ℤ) := by
  have addToSum : Primrec₂ (fun (_ : List ℤ) (step : ℤ × ℤ) => step.1 + step.2) :=
    (integerAdditionPrimrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) addToSum).of_eq ?_
  intro entries
  change entries.foldr (· + ·) 0 = entries.sum
  induction entries with
  | nil => rfl
  | cons head tail ih => rw [List.foldr_cons, List.sum_cons, ih]

end SignedArithmetic

section RecurrenceWindow

-- Project 03 · P.M65092 · lines 87–88
private def nextWindowValue (coefficients window : List ℤ) : ℤ :=
  ((List.range coefficients.length).map fun index =>
    coefficients.getD index 0 * window.getD (coefficients.length - 1 - index) 0).sum

-- Project 03 · P.M65092 · line 90
private def slideListWindow (coefficients window : List ℤ) : List ℤ :=
  window.tail ++ [nextWindowValue coefficients window]

-- Project 03 · P.M65092 · lines 92–93
private def initialListWindow (coefficients initial : List ℤ) : List ℤ :=
  (List.range coefficients.length).map fun index => initial.getD index 0

-- Project 03 · P.M65092 · lines 95–96
private def evaluateListWindow (coefficients initial : List ℤ) (steps : ℕ) : ℤ :=
  ((slideListWindow coefficients)^[steps] (initialListWindow coefficients initial)).getD 0 0

-- Project 03 · P.M65092 · lines 98–106
private theorem nextWindowValueFromFinState (coefficients : List ℤ) (state : Fin coefficients.length → ℤ) :
    nextWindowValue coefficients (List.ofFn state) =
      ∑ index : Fin coefficients.length, coefficients.get index * state (Fin.rev index) := by
  rw [← List.sum_ofFn, nextWindowValue]
  congr 1
  apply List.ext_getElem (by simp)
  intro index indexBound _
  simp only [List.length_map, List.length_range] at indexBound
  -- The reversed list position is the value of the reversed finite index.
  have reverseInWindow : coefficients.length - 1 - index < coefficients.length := by omega
  have reversePosition : coefficients.length - (index + 1) = coefficients.length - 1 - index := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, indexBound,
    reverseInWindow, reversePosition]

-- Project 03 · P.M65092 · lines 108–119
private theorem oneUpdateCommutesWithListWindow (coefficients : List ℤ) (positiveOrder : 0 < coefficients.length)
    (state : Fin coefficients.length → ℤ) :
    List.ofFn (reverseStateRecurrenceStep coefficients.length (fun index => coefficients.get index) state) =
      slideListWindow coefficients (List.ofFn state) := by
  unfold slideListWindow
  apply List.ext_getElem (by simp; omega)
  intro index indexBound _
  simp only [List.length_ofFn] at indexBound
  rw [List.getElem_ofFn]
  change (if shifts : index + 1 < coefficients.length then state ⟨index + 1, shifts⟩
    else ∑ i : Fin coefficients.length, coefficients.get i * state (Fin.rev i)) = _
  split_ifs with shifts
  · -- Every entry except the last reads the next entry of the old window.
    rw [List.getElem_append_left (by simp; omega)]
    simp
  · -- The last entry is the new term computed by the same reversed dot product.
    rw [List.getElem_append_right (by simp; omega)]
    simp [nextWindowValueFromFinState]

-- Project 03 · P.M65092 · lines 121–128
private theorem iteratedWindowMatchesFinState (coefficients : List ℤ) (positiveOrder : 0 < coefficients.length)
    (steps : ℕ) (state : Fin coefficients.length → ℤ) :
    (slideListWindow coefficients)^[steps] (List.ofFn state) =
      List.ofFn ((reverseStateRecurrenceStep coefficients.length (fun index => coefficients.get index))^[steps] state) := by
  have statesCommute : Function.Semiconj
      (List.ofFn : (Fin coefficients.length → ℤ) → List ℤ)
      (reverseStateRecurrenceStep coefficients.length (fun index => coefficients.get index))
      (slideListWindow coefficients) :=
    oneUpdateCommutesWithListWindow coefficients positiveOrder
  exact (statesCommute.iterate_right steps state).symm

-- Project 03 · P.M65092 · lines 130–137
private theorem emptyCoefficientWindow (steps : ℕ) :
    (slideListWindow [])^[steps] [] = [] ∨ (slideListWindow [])^[steps] [] = [0] := by
  induction steps with
  | zero => exact Or.inl rfl
  | succ steps previous =>
    right
    rw [Function.iterate_succ_apply']
    rcases previous with empty | singleton
    · rw [empty]
      rfl
    · rw [singleton]
      rfl

-- Project 03 · P.M65092 · lines 139–152
private theorem listWindowEvaluatesSpecifiedTerm (coefficients initial : List ℤ) (steps : ℕ) :
    evaluateListWindow coefficients initial steps = paddedSkolemSequence coefficients initial steps := by
  rcases Nat.eq_zero_or_pos coefficients.length with orderZero | positiveOrder
  · obtain rfl := List.length_eq_zero_iff.mp orderZero
    have startsEmpty : initialListWindow [] initial = [] := rfl
    rw [evaluateListWindow, startsEmpty]
    change ((slideListWindow [])^[steps] []).getD 0 0 = 0
    -- For order zero both possible list states return zero at index zero.
    rcases emptyCoefficientWindow steps with empty | singleton
    · rw [empty]
      rfl
    · rw [singleton]
      rfl
  · have startsFromFinState : initialListWindow coefficients initial =
        List.ofFn fun index : Fin coefficients.length => initial.getD index 0 := by
      apply List.ext_getElem (by simp [initialListWindow])
      intro index _ _
      simp [initialListWindow]
    rw [evaluateListWindow, startsFromFinState, iteratedWindowMatchesFinState coefficients positiveOrder]
    let finalState : Fin coefficients.length → ℤ :=
      (reverseStateRecurrenceStep coefficients.length (fun index => coefficients.get index))^[steps]
        (fun index => initial.getD index 0)
    change (List.ofFn finalState).getD 0 0 =
      if h : 0 < coefficients.length then finalState ⟨0, h⟩ else 0
    simp [List.getD_eq_getElem?_getD, positiveOrder]

end RecurrenceWindow

section PrimitiveRecurrenceOperations

-- Project 03 · P.M65092 · lines 154–162
private theorem nextWindowValuePrimrec : Primrec₂ nextWindowValue := by
  have order : Primrec (fun inputs : List ℤ × List ℤ => inputs.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have getCoefficient : Primrec₂ (fun (inputs : List ℤ × List ℤ) (index : ℕ) =>
      inputs.1.getD index 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have reversePosition : Primrec₂ (fun (inputs : List ℤ × List ℤ) (index : ℕ) =>
      inputs.1.length - 1 - index) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp (order.comp Primrec.fst) (Primrec.const 1)) Primrec.snd
  have getReversedEntry : Primrec₂ (fun (inputs : List ℤ × List ℤ) (index : ℕ) =>
      inputs.2.getD (inputs.1.length - 1 - index) 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) reversePosition
  have termInSum : Primrec₂ (fun (inputs : List ℤ × List ℤ) (index : ℕ) =>
      inputs.1.getD index 0 * inputs.2.getD (inputs.1.length - 1 - index) 0) :=
    integerMultiplicationPrimrec.comp getCoefficient getReversedEntry
  exact integerListSumPrimrec.comp (Primrec.list_map (Primrec.list_range.comp order) termInSum)

-- Project 03 · P.M65092 · lines 164–165
private theorem slideListWindowPrimrec : Primrec₂ slideListWindow :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) nextWindowValuePrimrec

-- Project 03 · P.M65092 · lines 167–169
private theorem initialListWindowPrimrec : Primrec₂ initialListWindow :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

-- Project 03 · P.M65092 · lines 171–177
private theorem evaluateListWindowPrimrec :
    Primrec fun input : (List ℤ × List ℤ) × ℕ => evaluateListWindow input.1.1 input.1.2 input.2 := by
  have stateAtIndex : Primrec (fun input : (List ℤ × List ℤ) × ℕ =>
      (slideListWindow input.1.1)^[input.2] (initialListWindow input.1.1 input.1.2)) :=
    Primrec.nat_iterate Primrec.snd
      (initialListWindowPrimrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (slideListWindowPrimrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.list_getD 0).comp stateAtIndex (Primrec.const 0)

-- Project 03 · P.M65092 · lines 179–180
/-- The padded recurrence's term evaluation is computable for arbitrary integer lists. -/
theorem computePaddedRecurrenceTerms : RecSeqListComputableSpec :=
  (evaluateListWindowPrimrec.of_eq fun input =>
    listWindowEvaluatesSpecifiedTerm input.1.1 input.1.2 input.2).to_comp

end PrimitiveRecurrenceOperations

end SkolemZeroTeaching
