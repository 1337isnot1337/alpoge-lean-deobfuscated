import P.Roth.S.SkolemProblemSpecifications

/-!
# Describe all recurrence zeros by a prefix and one period

For a fixed list input, the uniform periodicity hypothesis gives a positive
period L and says that the zero predicate agrees at congruent indices
strictly after a cutoff B. The description lists each zero in [0, B], and
records the progression (s, L) for each zero s in [B + 1, B + L].

A late index k has offset (k - (B + 1)) % L in that first tail window.
The representative is congruent to k and no larger than k. Conversely a
reported progression starts strictly after B, so the two indices satisfy
the hypotheses for transferring a zero. This uses periodicity of the zero
predicate, not of the sequence values.

Source: [project-03 P.M96593, lines 8–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M96593.lean#L8-L139).
The cutoff, the period, and recurrence evaluation are supplied as computable
inputs. The periodicity premise is not established by this module.
-/

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M96593 · lines 8–13
private theorem integerMagnitudeLeCode (value : ℤ) : value.natAbs ≤ Encodable.encode value := by
  rcases value with magnitude | magnitude
  · change magnitude ≤ 2 * magnitude
    omega
  · change magnitude + 1 ≤ 2 * magnitude + 1
    omega

-- Project 03 · P.M96593 · lines 15–16
private def maximumIntegerCode (entries : List ℤ) : ℕ :=
  entries.foldr (fun value greatest => max (Encodable.encode value) greatest) 0

-- Project 03 · P.M96593 · lines 18–26
private theorem entryMagnitudeLeMaximumCode {entries : List ℤ} {value : ℤ}
    (isEntry : value ∈ entries) : value.natAbs ≤ maximumIntegerCode entries := by
  induction entries with
  | nil => simp at isEntry
  | cons head tail tailBound =>
    change value.natAbs ≤ max (Encodable.encode head) (maximumIntegerCode tail)
    rcases List.mem_cons.mp isEntry with rfl | inTail
    · exact (integerMagnitudeLeCode value).trans (le_max_left _ _)
    · exact (tailBound inTail).trans (le_max_right _ _)

-- Project 03 · P.M96593 · lines 28–31
private theorem maximumIntegerCodePrimrec : Primrec maximumIntegerCode := by
  have updateMaximum : Primrec₂ (fun (_ : List ℤ) (step : ℤ × ℕ) =>
      max (Encodable.encode step.1) step.2) :=
    (Primrec.nat_max.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) updateMaximum).of_eq fun _ => rfl

-- Project 03 · P.M96593 · lines 33–50
private theorem computableBoundedScan {α β : Type*} [Primcodable α] [Primcodable β]
    {limit : α → ℕ} {keep : α → ℕ → Bool} {emit : α → ℕ → β}
    (limitComputable : Computable limit) (keepComputable : Computable₂ keep)
    (emitComputable : Computable₂ emit) :
    Computable fun input => ((List.range (limit input)).filter (keep input)).map (emit input) := by
  let step : α → ℕ × List β → List β := fun input (index, output) =>
    cond (keep input index) (output ++ [emit input index]) output
  have sameScan (input : α) (count : ℕ) :
      ((List.range count).filter (keep input)).map (emit input) =
        Nat.rec (motive := fun _ => List β) [] (fun index output => step input (index, output)) count := by
    induction count with
    | zero => rfl
    | succ count previous =>
      rw [List.range_succ, List.filter_append, List.map_append, previous]
      cases currentTest : keep input count <;> simp [step, currentTest]
  -- A recursion state consists of the current index and the output so far.
  have inputProjection : Computable (fun state : α × (ℕ × List β) => state.1) :=
    Computable.fst
  have indexProjection : Computable (fun state : α × (ℕ × List β) => state.2.1) :=
    Computable.fst.comp Computable.snd
  have outputProjection : Computable (fun state : α × (ℕ × List β) => state.2.2) :=
    Computable.snd.comp Computable.snd
  have stepComputable : Computable₂ step :=
    (Computable.cond (keepComputable.comp inputProjection indexProjection)
      (Computable.list_concat.comp outputProjection
        (emitComputable.comp inputProjection indexProjection)) outputProjection).to₂
  exact (Computable.nat_rec limitComputable (Computable.const []) stepComputable).of_eq
    fun input => (sameScan input (limit input)).symm

-- The two projections of the description use disjoint windows.
private def prefixZeroIndices (isZero : ℕ → Bool) (firstTailIndex : ℕ) : List ℕ :=
  (List.range firstTailIndex).filter isZero

private def tailZeroProgressions (isZero : ℕ → Bool) (firstTailIndex period : ℕ) :
    List (ℕ × ℕ) :=
  ((List.range period).filter (fun offset => isZero (firstTailIndex + offset))).map
    (fun offset => (firstTailIndex + offset, period))

-- Project 03 · P.M96593 · lines 52–58
private def describeZeros (periodOfOrder : ℕ → ℕ) (cutoff : ℕ → ℕ → ℕ)
    (input : List ℤ × List ℤ) : List ℕ × List (ℕ × ℕ) :=
  let order := input.1.length
  let height := maximumIntegerCode (input.1 ++ input.2)
  let firstTailIndex := cutoff order height + 1
  let isZero := fun index => decide (paddedSkolemSequence input.1 input.2 index = 0)
  (prefixZeroIndices isZero firstTailIndex, tailZeroProgressions isZero firstTailIndex (periodOfOrder order))

-- Project 03 · P.M96593 · lines 60–84
private theorem describeZerosComputable {periodOfOrder : ℕ → ℕ} {cutoff : ℕ → ℕ → ℕ}
    (evaluate : RecSeqListComputableSpec) (periodComputable : Computable periodOfOrder)
    (cutoffComputable : Computable₂ cutoff) : Computable (describeZeros periodOfOrder cutoff) := by
  let order : (List ℤ × List ℤ) → ℕ := fun input => input.1.length
  let height : (List ℤ × List ℤ) → ℕ := fun input => maximumIntegerCode (input.1 ++ input.2)
  let firstTailIndex : (List ℤ × List ℤ) → ℕ := fun input => cutoff (order input) (height input) + 1
  let period : (List ℤ × List ℤ) → ℕ := fun input => periodOfOrder (order input)
  let isZero : (List ℤ × List ℤ) → ℕ → Bool :=
    fun input index => decide (paddedSkolemSequence input.1 input.2 index = 0)
  let tailIndex : (List ℤ × List ℤ) → ℕ → ℕ := fun input offset => firstTailIndex input + offset
  have orderComputable : Computable order := Computable.list_length.comp Computable.fst
  have heightComputable : Computable height :=
    maximumIntegerCodePrimrec.to_comp.comp (Computable.list_append.comp Computable.fst Computable.snd)
  have firstTailIndexComputable : Computable firstTailIndex :=
    Primrec.nat_add.to_comp.comp (cutoffComputable.comp orderComputable heightComputable)
      (Computable.const 1)
  have inputPeriodComputable : Computable period := periodComputable.comp orderComputable
  have testZeroComputable : Computable₂ isZero :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const (0 : ℤ))).to_comp.comp evaluate
  have tailIndexComputable : Computable₂ tailIndex :=
    Primrec.nat_add.to_comp.comp (firstTailIndexComputable.comp Computable.fst) Computable.snd
  -- In the prefix we keep the index itself. In the tail we keep the start and period.
  have prefixComputable : Computable (fun input => prefixZeroIndices (isZero input) (firstTailIndex input)) := by
    have copyIndex : Computable₂ (fun (_ : List ℤ × List ℤ) (index : ℕ) => index) :=
      Computable.snd
    exact (computableBoundedScan firstTailIndexComputable testZeroComputable copyIndex).of_eq
      fun input => by
        change ((List.range (firstTailIndex input)).filter (isZero input)).map id =
          (List.range (firstTailIndex input)).filter (isZero input)
        exact List.map_id _
  have progressionsComputable : Computable
      (fun input => tailZeroProgressions (isZero input) (firstTailIndex input) (period input)) :=
    computableBoundedScan inputPeriodComputable
      (testZeroComputable.comp Computable.fst tailIndexComputable)
      (Computable.pair tailIndexComputable (inputPeriodComputable.comp Computable.fst))
  exact (prefixComputable.pair progressionsComputable).of_eq fun _ => rfl

-- Project 03 · P.M96593 · lines 118–126, factored
private theorem canonicalTailOffsetProperties {firstTailIndex period index : ℕ}
    (positivePeriod : 0 < period) (inTail : firstTailIndex ≤ index) :
    let offset := (index - firstTailIndex) % period
    offset < period ∧ firstTailIndex + offset ≤ index ∧
      index % period = (firstTailIndex + offset) % period := by
  dsimp only
  have recoverIndex : firstTailIndex + (index - firstTailIndex) = index := by omega
  refine ⟨Nat.mod_lt _ positivePeriod, ?_, ?_⟩
  · exact (Nat.add_le_add_left (Nat.mod_le _ _) firstTailIndex).trans (le_of_eq recoverIndex)
  · have sameClass := Nat.ModEq.add_left firstTailIndex (Nat.mod_modEq (index - firstTailIndex) period)
    rw [recoverIndex] at sameClass
    exact sameClass.symm

-- Project 03 · P.M96593 · lines 113–135, factored
private theorem zeroIffInSplitDescription (valueAt : ℕ → ℤ) (cutoff period index : ℕ)
    (positivePeriod : 0 < period)
    (tailAgrees : ZerosPeriodicStrictlyAfter valueAt period cutoff) :
    valueAt index = 0 ↔
      index ∈ prefixZeroIndices (fun n => decide (valueAt n = 0)) (cutoff + 1) ∨
      ∃ progression ∈ tailZeroProgressions (fun n => decide (valueAt n = 0)) (cutoff + 1) period,
        progression.1 ≤ index ∧ index % progression.2 = progression.1 % progression.2 := by
  unfold prefixZeroIndices tailZeroProgressions
  constructor
  · intro isZero
    by_cases inPrefix : index ≤ cutoff
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true isZero⟩)
    · have inTail : cutoff + 1 ≤ index := by omega
      let offset := (index - (cutoff + 1)) % period
      obtain ⟨offsetInWindow, representativeLeIndex, sameResidue⟩ :
          offset < period ∧ cutoff + 1 + offset ≤ index ∧
            index % period = (cutoff + 1 + offset) % period :=
        canonicalTailOffsetProperties positivePeriod inTail
      have representativeInTail : cutoff < cutoff + 1 + offset := by omega
      have representativeZero :=
        (tailAgrees index _ (by omega) representativeInTail sameResidue).mp isZero
      refine Or.inr ⟨(cutoff + 1 + offset, period), ?_, representativeLeIndex, sameResidue⟩
      exact List.mem_map.mpr ⟨offset,
        List.mem_filter.mpr ⟨List.mem_range.mpr offsetInWindow, decide_eq_true representativeZero⟩, rfl⟩
  · rintro (listedPrefix | ⟨progression, listedProgression, startsBefore, sameResidue⟩)
    · exact of_decide_eq_true (List.mem_filter.mp listedPrefix).2
    · obtain ⟨offset, keptOffset, rfl⟩ := List.mem_map.mp listedProgression
      have startZero := of_decide_eq_true (List.mem_filter.mp keptOffset).2
      have startInTail : cutoff < cutoff + 1 + offset := by omega
      have startLeIndex : cutoff + 1 + offset ≤ index := startsBefore
      exact (tailAgrees index _ (startInTail.trans_le startLeIndex) startInTail sameResidue).mpr startZero

-- Project 03 · P.M96593 · lines 86–135
private theorem recurrenceZeroIffDescribed {periodOfOrder : ℕ → ℕ} {cutoff : ℕ → ℕ → ℕ}
    (periodic : UniformZeroPeriodicity periodOfOrder cutoff) (input : List ℤ × List ℤ) (index : ℕ) :
    paddedSkolemSequence input.1 input.2 index = 0 ↔ index ∈ (describeZeros periodOfOrder cutoff input).1 ∨
      ∃ progression ∈ (describeZeros periodOfOrder cutoff input).2,
        progression.1 ≤ index ∧ index % progression.2 = progression.1 % progression.2 := by
  obtain ⟨coefficients, initial⟩ := input
  let height := maximumIntegerCode (coefficients ++ initial)
  have coefficientBound (slot : Fin coefficients.length) : |coefficients.get slot| ≤ (height : ℤ) := by
    rw [Int.abs_eq_natAbs]
    have inInputs : coefficients.get slot ∈ coefficients ++ initial :=
      List.mem_append.mpr (Or.inl (by simp))
    exact_mod_cast entryMagnitudeLeMaximumCode inInputs
  have initialValueBound (slot : Fin coefficients.length) : |initial.getD slot 0| ≤ (height : ℤ) := by
    rw [Int.abs_eq_natAbs]
    by_cases hasEntry : (slot : ℕ) < initial.length
    · rw [List.getD_eq_getElem _ _ hasEntry]
      have inInputs : initial[slot.val] ∈ coefficients ++ initial :=
        List.mem_append.mpr (Or.inr (List.getElem_mem hasEntry))
      exact_mod_cast entryMagnitudeLeMaximumCode inInputs
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  obtain ⟨positivePeriod, tailAgrees⟩ := periodic coefficients.length height
    (fun slot => coefficients.get slot) (fun slot => initial.getD slot 0) coefficientBound initialValueBound
  exact zeroIffInSplitDescription (paddedSkolemSequence coefficients initial)
    (cutoff coefficients.length height) (periodOfOrder coefficients.length) index positivePeriod tailAgrees

-- Project 03 · P.M96593 · lines 137–139
/-- Computable tail periodicity and finite recurrence evaluation describe all zeros. -/
theorem computableZeroSetFromTailPeriodicity : SkolemZeroSetOfPeriodicSpec := by
  intro evaluate periodOfOrder cutoff periodComputable cutoffComputable periodic
  exact ⟨describeZeros periodOfOrder cutoff,
    describeZerosComputable evaluate periodComputable cutoffComputable, recurrenceZeroIffDescribed periodic⟩

end SkolemZeroTeaching
