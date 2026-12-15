/- Reading edition
Constructs jointly nondegenerate lifted residues and remainder coordinates for a shifted
integer digit combination with an explicit bound on decomposition errors.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.AuxiliaryBounds.A.ApproximateUniformPairCompletion
public import P.AuxiliaryBounds.P.PackedDigitShiftBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def shiftedDigitCombination (H N' : ℕ) (v : ℤ) : SampleDomain → ℤ := fun o => packedDigitValue H N' o + v * digitDifference N' o

def sourceDigitIndices (H N' : ℕ) : Finset CoordSlot := {digitIndex H 0, digitIndex N' 1, digitIndex N' 2}

def remainderCount (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure ShiftedResidueDecomposition (p n H N' : ℕ) [NeZero p] (v : ℤ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : SampleDomain → ZMod (p ^ (n + 1))
  E₂ : SampleDomain → ZMod (p ^ (n + 1))
  R : SampleDomain → Fin (remainderCount p n H N')
  R' : SampleDomain → Fin (remainderCount p n H N')
  exists_uniform_multiplier_of_lifts : Uniform2 fun o => (E₁ o, E₂ o, R o, R' o)
  firstCompat : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = firstCoord o + (v : ZMod (p ^ n)) * secondCoord o
  secondCompat : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = secondCoord o
  dec : prob (fun o => shiftedDigitCombination H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  liftMap3 : prob (fun o => shiftedDigitCombination H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (remainderCount p n H N') × Fin (remainderCount p n H N') →
      ((m : sourceDigitIndices H N') → Fin (SizedIndex.size (m : CoordSlot))))
    (g : ((m : sourceDigitIndices H N') → Fin (SizedIndex.size (m : CoordSlot))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (remainderCount p n H N') × Fin (remainderCount p n H N')),
    prob (fun o => restrictTo (sourceDigitIndices H N') o ≠ f (E₁ o, secondCoord o, R o, R' o)) ≤ τ ∧
      prob (fun o => (E₁ o, secondCoord o, R o, R' o) ≠ g (restrictTo (sourceDigitIndices H N') o)) ≤ τ

theorem exists_shiftedResidueDecomposition {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (hWitness : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)}
    {τ₀ : ℝ} (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) (hi : Indep secondCoord (pair2 (packedDigitValue H N') firstCoord))
    (h₁ : prob (fun o => firstCoord o ≠ project2 (p ^ n) (packedDigitValue H N') o) ≤ τ₀)
    (h₂ : prob (fun o => secondCoord o ≠ project2 (p ^ n) (digitDifference N') o) ≤ τ₀) :
    Nonempty (ShiftedResidueDecomposition p n H N' v firstCoord secondCoord
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : Uniform2 (restrictTo (tripleIndices H N')) := coordinate_restriction_nondegenerate _
  have hTUApplied := prob_mem_image_le_of_inj_on hTU (encodeSplitDigits p n H N' v) (encode_split_digits_inj_on_range hH) (card_split_encoding_le_domain hH hN hHp)
  have hRestrictedLoc : Loc fun o => encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o) :=
    (Locality.loc_restrict _).comp (encodeSplitDigits p n H N' v)
  have hShearNondeg : Uniform2 fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) :=
    Locality.nondegenerate_comp_equiv hCoordPairNondeg
      ⟨fun selectedCoordinates => (selectedCoordinates.1 + (v : ZMod (p ^ n)) * selectedCoordinates.2, selectedCoordinates.2), fun selectedCoordinates => (selectedCoordinates.1 - (v : ZMod (p ^ n)) * selectedCoordinates.2, selectedCoordinates.2),
        fun selectedCoordinates => by simp, fun selectedCoordinates => by simp⟩
  have h0 : prob (fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) ≠
      (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [project2] at hb1 hb2
    rw [packed_integer_eq_of_restrict hH hN] at hb1
    rw [quotient_difference_eq_of_restrict (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show firstCoord o + (v : ZMod (p ^ n)) * secondCoord o = ((linearCombo3 v (restrictTo (tripleIndices H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold linearCombo3
    push_cast
    ring
  obtain ⟨Z, hZConditions, hZEstimate⟩ := exists_nondegenerate_pair_completion hRestrictedLoc hTUApplied hShearNondeg h0
  obtain ⟨e, he, hEPairCondition⟩ := exists_nondegenerate_indep (ZMod p) hZConditions.1
  have hNestedPairNondeg : Uniform2 (pair2 (pair2 (fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o)) Z) e) :=
    nondegenerate_pair_iff.2 ⟨hZConditions, he, hEPairCondition.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (appendBasePDigit p n t.1.1.1 t.1.2.1, appendBasePDigit p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hEvalXD := joinDigits_injective (p := p) (n := n)
        (show (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (x, d) =
          (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (x₂, d₂) from h1)
      have hEvalYDPrime := joinDigits_injective (p := p) (n := n)
        (show (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (y, d') =
          (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at hEvalXD hEvalYDPrime
      obtain ⟨rfl, rfl⟩ := hEvalXD
      obtain ⟨rfl, rfl⟩ := hEvalYDPrime
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have hEquivTransport := Locality.nondegenerate_comp_equiv hNestedPairNondeg (Equiv.ofBijective F hF)
  have hg := prob_digit_triple_failure_le (n := n) hH hN hWitness hv'
  have hZMismatchBound : prob (fun o => Z o ≠ (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).2) ≤
      prob (fun o => ¬ linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o)) + (τ₀ + τ₀) := hZEstimate
  have key : ∀ A : SampleDomain → Prop, (∀ o, (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) =
      (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).1 → Z o = (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).2 →
      linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o) → ¬ A o) →
      prob A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : prob A ≤ prob (fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) ≠
        (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).1) +
        prob (fun o => Z o ≠ (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).2 ∨
          ¬ linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o)) := by
      refine FiniteProbability.event_measure_le_add_of_imp_or ?_
      intro o h1 h2 hFinalPremise
      refine hA o (not_not.mp h1) ?_ ?_ hFinalPremise
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : prob (fun o => Z o ≠ (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).2 ∨
        ¬ linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o)) ≤
        prob (fun o => Z o ≠ (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).2) +
        prob (fun o => ¬ linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o)) := by
      refine FiniteProbability.event_measure_le_add_of_imp_or ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have hTwoMulDivFactor : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hFourMulDivFactor : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, hTwoMulDivFactor] at hg
    rw [e2, hFourMulDivFactor]
    linarith
  have hL : ∀ o w, shiftedDigitCombination H N' w o = linearCombo3 w (restrictTo (tripleIndices H N') o) := by
    intro o w
    unfold shiftedDigitCombination linearCombo3
    rw [packed_integer_eq_of_restrict hH hN, quotient_difference_eq_of_restrict hN]
  have hShearEqFstImplies : ∀ o, (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) = (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).1 →
      Z o = (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).2 → linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o) →
      (appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1, secondCoord o, (Z o).2.1, (Z o).2.2) =
        encodeLinearFormData p n H N' v (restrictTo (tripleIndices H N') o) := by
    intro o hA hB hG
    have hA1 : firstCoord o + (v : ZMod (p ^ n)) * secondCoord o = (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : secondCoord o = (encodeSplitDigits p n H N' v (restrictTo (tripleIndices H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, join_encoded_digits_eq_linear_combo hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1
    E₂ := fun o => appendBasePDigit p n (secondCoord o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    exists_uniform_multiplier_of_lifts := hEquivTransport
    firstCompat := fun o => joinDigits_cast_down _ _
    secondCompat := fun o => joinDigits_cast_down _ _
    dec := ?_
    liftMap3 := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG hNonzero
    apply hNonzero
    have h := congrArg (fun t => t.1) (hShearEqFstImplies o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (hShearEqFstImplies o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := val_add_mul_toFinClamped_eq (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG hNonzero
    apply hNonzero
    have h := congrArg (fun t => t.1) (hShearEqFstImplies o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (hShearEqFstImplies o hA hB hG)
    have hY : secondCoord o = (quotientDifference (restrictTo (tripleIndices H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * appendBasePDigit p n (secondCoord o) (e o) =
        (linearCombo3 (v + p) (restrictTo (tripleIndices H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, prime_mul_joinDigits_eq hY, linear_combo_add_p]
      unfold encodeLinearFormData
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := val_add_mul_toFinClamped_eq (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨decodeLinearFormData p n H N' v, encodeLinearFormData p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG hNonzero
      apply hNonzero
      exact ((congrArg (decodeLinearFormData p n H N' v) (hShearEqFstImplies o hA hB hG)).trans (decode_encode_of_in_range hH hG)).symm
    · intro o hA hB hG hNonzero
      exact hNonzero (hShearEqFstImplies o hA hB hG)

end ZeroEstimates
