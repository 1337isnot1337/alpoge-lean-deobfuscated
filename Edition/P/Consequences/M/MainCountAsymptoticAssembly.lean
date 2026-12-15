/- Reading edition
Bounds power sums by Y^14 and converts indicator sums into filtered cardinalities, then
combines the supplied estimates to obtain the main asymptotic count with explicit error
terms.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem sum_pow_thirteen_le {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem sum_indicator_eq_card_filter {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, realIndicator (P q) = ((U.filter P).card : ℝ) := by
  simp [realIndicator, Finset.sum_boole]

theorem main_count_asymptotic : TruncatedCountFromSieveBounds := by
  classical
  intro hPLe hTermLe2 truncatedSupportFiber hApproximation C₁ C₂ hTop2 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (truncatedSupportFiber 1 (Y * X) (X ^ 2)).toFinset ∪
    (truncatedSupportFiber (-1) (Y * X) (X ^ 2)).toFinset with hU
  have hUSpec15 : ∀ q ∈ U, discriminantForm q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, truncatedDiscriminantLattice,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have hNondegU : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, discriminantForm q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have hApproachValue : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right hApproachValue (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, truncatedDiscriminantLattice, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, realIndicator (IsMinimalPair q.1 q.2 ∧ (conductorWithLocalExponents f q.1 q.2 : ℝ) ≤ X) := by
    rw [sum_indicator_eq_card_filter]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (hUSpec15 q hq).1, hN⟩, (hUSpec15 q hq).2⟩
  have htail : |∑ q ∈ U, (realIndicator (IsMinimalPair q.1 q.2 ∧
        (conductorWithLocalExponents f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, signedDiscriminantCutoff f X m q.1 q.2)| ≤
      9 * (primeFactorPowerConstant n : ℝ) ^ 2 * combinedCountingBound2 C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, realIndicator (HasLargeSupportedIndex f X Y q.1 q.2) *
          (9 * 3 ^ (conductorAwayFromTwoThree q.1 q.2).primeFactors.card) ≤
        realIndicator (HasLargeSupportedIndex f X Y q.1 q.2) *
          (9 * ((primeFactorPowerConstant n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold realIndicator
      split_ifs with h
      · gcongr
        exact hApproximation f n X Y hX hY q.1 q.2 h
      · simp
    have hCount := hTop2 f n X Y hY hYX (U.filter fun q => HasLargeSupportedIndex f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have hExp : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |realIndicator (IsMinimalPair q.1 q.2 ∧
            (conductorWithLocalExponents f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, signedDiscriminantCutoff f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, realIndicator (HasLargeSupportedIndex f X Y q.1 q.2) *
            (9 * 3 ^ (conductorAwayFromTwoThree q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => hPLe f X Y hY q.1 q.2 (hUSpec15 q hq).1
      _ ≤ ∑ q ∈ U, realIndicator (HasLargeSupportedIndex f X Y q.1 q.2) *
            (9 * ((primeFactorPowerConstant n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => HasLargeSupportedIndex f X Y q.1 q.2).card : ℝ) *
            (9 * ((primeFactorPowerConstant n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, sum_indicator_eq_card_filter]
      _ ≤ combinedCountingBound2 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((primeFactorPowerConstant n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [hExp]; ring
  have hSumBound4 : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, signedDiscriminantCutoff f X m q.1 q.2 -
        archimedeanVolumeFactor * weightedResidueAverage f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, signedDiscriminantCutoff f X m q.1 q.2 -
            archimedeanVolumeFactor * weightedResidueAverage f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => hTermLe2 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U hUSpec15
            (hNondegU m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact sum_pow_thirteen_le (by linarith)
  have hsplit : (S.card : ℝ) -
      archimedeanVolumeFactor * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weightedResidueAverage f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (realIndicator (IsMinimalPair q.1 q.2 ∧ (conductorWithLocalExponents f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, signedDiscriminantCutoff f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, signedDiscriminantCutoff f X m q.1 q.2 -
        archimedeanVolumeFactor * weightedResidueAverage f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end ArithmeticResults.ConductorCount2
