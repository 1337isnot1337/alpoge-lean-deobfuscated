/- Reading edition
Establishes nonnegativity and tail bounds for packed digits, proves distributional
invariance under quotient replacement, and bounds the probability of failure of a digit
condition.
-/

module
public import P.AuxiliaryBounds.P.PrimePowerLinearFormEncoding
public import P.AuxiliaryBounds.P.PackedDigitCoordinates
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {p n H N' : ℕ} {v : ℤ}

theorem packed_integer_nonneg (x : DigitTriple H N') : 0 ≤ packedInteger x := by
  unfold packedInteger remainderDigit firstQuotientDigit
  positivity

theorem packed_add_quotient_diff_nonneg (x : DigitTriple H N') : 0 ≤ packedInteger x + H * quotientDifference x := by
  have e : packedInteger x + H * quotientDifference x = remainderDigit x + H * secondQuotientDigit x := by unfold packedInteger quotientDifference; ring
  rw [e]
  unfold remainderDigit secondQuotientDigit
  positivity

theorem abs_mul_quotient_difference_le (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : DigitTriple H N') :
    |w * quotientDifference x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := first_quotient_digit_bounds (H := H) hN x
  obtain ⟨hXBound, b1⟩ := second_quotient_digit_bounds (H := H) hN x
  have hY : |quotientDifference x| ≤ N' := by
    unfold quotientDifference
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem prob_packed_digit_outside_le (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    prob (fun o => packedDigitValue H N' o < K ∨ (M : ℤ) ≤ packedDigitValue H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, hXSpec12⟩ := exists_nondegenerate_packed hH hN
  have e : (fun o => packedDigitValue H N' o < K ∨ (M : ℤ) ≤ packedDigitValue H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← hXSpec12]
    simp only [lift2]
    apply propext
    omega
  rw [e, Locality.prob_uniform_pred hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert card_filter_val_lt_or_le (N := H * N') K M)

theorem prob_packed_add_digit_diff_eq (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    prob (fun o => P (packedDigitValue H N' o + H * digitDifference N' o)) = prob (fun o => P (packedDigitValue H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := exists_rename_digit_shift hH hN
  obtain ⟨X, hX, hXSpec12⟩ := exists_nondegenerate_packed hH hN
  have hloc : Loc (fun o => P (packedDigitValue H N' o)) := by
    rw [← hXSpec12]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← prob_rename g hloc]
  have e : ∀ o, packedDigitValue H N' o + H * digitDifference N' o = packedDigitValue H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem prob_digit_triple_failure_le [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (hWitness : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    prob (fun o => ¬ linearFormsInRange p n H N' v (restrictTo (tripleIndices H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have hHNLtDivAdd : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have hVShiftLe : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have b1 : prob (fun o => ¬ (0 ≤ linearCombo3 v (restrictTo (tripleIndices H N') o) ∧
      linearCombo3 v (restrictTo (tripleIndices H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (FiniteProbability.prob_mono ?_)
      (prob_packed_digit_outside_le hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [packed_integer_eq_of_restrict hH hN o]
    have hw := abs_le.mp (abs_mul_quotient_difference_le hN hWitness (restrictTo (tripleIndices H N') o))
    have hU := packed_integer_nonneg (restrictTo (tripleIndices H N') o)
    unfold linearCombo3 at ho
    generalize v * quotientDifference (restrictTo (tripleIndices H N') o) = w at ho hw
    generalize packedInteger (restrictTo (tripleIndices H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have hBaseChangeNot : prob (fun o => ¬ (0 ≤ linearCombo3 (v + p) (restrictTo (tripleIndices H N') o) ∧
      linearCombo3 (v + p) (restrictTo (tripleIndices H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := prob_packed_add_digit_diff_eq hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (FiniteProbability.prob_mono ?_) (hs.trans_le
      (prob_packed_digit_outside_le hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [packed_integer_eq_of_restrict hH hN o, quotient_difference_eq_of_restrict (H := H) hN o]
    have e : linearCombo3 (v + p) (restrictTo (tripleIndices H N') o) = (packedInteger (restrictTo (tripleIndices H N') o) +
        H * quotientDifference (restrictTo (tripleIndices H N') o)) + (v + p - H) * quotientDifference (restrictTo (tripleIndices H N') o) := by
      unfold linearCombo3
      ring
    rw [e] at ho
    have hw := abs_le.mp (abs_mul_quotient_difference_le hN hVShiftLe (restrictTo (tripleIndices H N') o))
    have hU := packed_add_quotient_diff_nonneg (restrictTo (tripleIndices H N') o)
    generalize (v + p - H) * quotientDifference (restrictTo (tripleIndices H N') o) = w at ho hw
    generalize packedInteger (restrictTo (tripleIndices H N') o) + H * quotientDifference (restrictTo (tripleIndices H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or ?_) ((add_le_add b1 hBaseChangeNot).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have hHNPos : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at hHNLtDivAdd ⊢
    generalize H * N' = N at hHNLtDivAdd ⊢
    generalize p ^ (n + 1) = Q at hHNLtDivAdd ⊢
    omega
  have hHNeZero : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hNNeZero : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) hHNPos.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end ZeroEstimates
