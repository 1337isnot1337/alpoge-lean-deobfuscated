/- Reading edition
Constructs a measurable cutoff comparing the next shifted profile with the preceding
supremum through inequalities for truncated subtraction and pointwise minima.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.ShiftedProfileCutoff
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem shifted_triangle_apply (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    shiftMonomialRows r k' (totalDegreeCutoffMonomialTable r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [shiftMonomialRows, totalDegreeCutoffMonomialTable]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem shifted_sup_eq_zero_of_no_support {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : shiftedProfileSup r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [shifted_triangle_apply, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem shifted_triangle_le_sup {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    shiftMonomialRows r k' (totalDegreeCutoffMonomialTable r (r - k') k' f) i j μ ≤ shiftedProfileSup r k f i j μ :=
  Finset.le_sup (f := fun k' => shiftMonomialRows r k' (totalDegreeCutoffMonomialTable r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def shiftedWindowWeight (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem next_shift_cutoff_comparisons (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ ≤ shiftedWindowWeight r k f i μ ∨
        shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ ≤ shiftedProfileSup r k f i j μ) ∧
      (shiftedProfileSup r k f i j μ ≤ shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ ∨
        shiftedWindowWeight r k f i μ ≤ shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [shifted_triangle_apply]
  unfold shiftedWindowWeight
  by_cases hRowEq2 : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos hRowEq2]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (shifted_triangle_le_sup (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [shifted_triangle_apply, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), shifted_sup_eq_zero_of_no_support (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), shifted_sup_eq_zero_of_no_support (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg hRowEq2, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem exists_cutoff_shifted_sup_succ (hf : AdmissibleBandProfile p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ admissibleWindow p, shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        shiftedProfileSup r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ admissibleWindow p, min (shiftedProfileSup r k f i j μ) (c i μ) ≤
        min (shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨shiftedWindowWeight r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (next_shift_cutoff_comparisons hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (next_shift_cutoff_comparisons hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end ZetaTheory.IsSaturated2.ShiftedProfileCutoff
