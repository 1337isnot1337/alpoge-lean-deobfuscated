/- Reading edition
Under stage hypotheses, proves profile quantities and thresholds vanish beyond the final
stage, decrease stepwise, and stay bounded by the weight bound plus one plus the stage
count.
-/

module
public import P.ZeroEstimates.A.AdjustedProfileInterlacingAndGap
public import P.AuxiliaryBounds.I.IntegerShearBranchingData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.BarrierStageProfiles
open ZeroEstimates.ExceptionRate

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem start_index_le_depth (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.hNBound5
  have h2 : 0 < 1 / (2 * e) := by have := H.tPowInvPos; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem threshold_eq_zero_of_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.T e x y w i = 0 :=
  (ExceptionRate.T_antitone_and_eventually_zero H).2 i (by omega)

theorem ackermannBound_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.cappedThreshold e x y w i = 0 := by
  unfold ExceptionRate.cappedThreshold
  rw [threshold_eq_zero_of_le H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.pos_twisted.le

theorem q_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.q e x y w n i = 0 := by
  unfold ExceptionRate.q
  rw [ackermannBound_eq_zero H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem p_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.p e x y w n i = 0 := by
  unfold ExceptionRate.p ExceptionRate.tau2
  rw [q_eq_zero H hi, ackermannBound_eq_zero H hi, threshold_eq_zero_of_le H hi]
  norm_num

theorem upperThreshold_eq_zero (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : ThresholdIteration.upperThreshold2 γ e w i = 0 := by
  unfold ThresholdIteration.upperThreshold2 ThresholdIteration.shiftedProfile2
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem lowerThreshold_eq_zero (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : ThresholdIteration.lowerThreshold2 e w i = 0 := by
  unfold ThresholdIteration.lowerThreshold2
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem upperThreshold_succ_le (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    ThresholdIteration.upperThreshold2 γ e w (i + 1) ≤ ThresholdIteration.upperThreshold2 γ e w i := by
  have h1 : ThresholdIteration.shiftedProfile2 γ w (i + 1) = w i := by
    unfold ThresholdIteration.shiftedProfile2
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ ThresholdIteration.shiftedProfile2 γ w i := by
    unfold ThresholdIteration.shiftedProfile2
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold ThresholdIteration.upperThreshold2
  exact max_le_max (by linarith) le_rfl

theorem lowerThreshold_succ_le (hw : Antitone w) (i : ℕ) : ThresholdIteration.lowerThreshold2 e w (i + 1) ≤ ThresholdIteration.lowerThreshold2 e w i := by
  unfold ThresholdIteration.lowerThreshold2
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem upperThreshold_le (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    ThresholdIteration.upperThreshold2 γ e w i ≤ S + 1 := by
  have h1 : ThresholdIteration.shiftedProfile2 γ w i ≤ S + 1 := by
    unfold ThresholdIteration.shiftedProfile2
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold ThresholdIteration.upperThreshold2
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem lowerThreshold_le (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    ThresholdIteration.lowerThreshold2 e w i ≤ S + 1 := by
  unfold ThresholdIteration.lowerThreshold2
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem upperTerm_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.scaledThreshold e x y w i = 0 :=
  upperThreshold_eq_zero _ H.tPowInvPos H.zero_of_ge (start_index_le_depth H) hi

theorem lowerTerm_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.sideLength3 e w i = 0 :=
  lowerThreshold_eq_zero H.tPowInvPos H.zero_of_ge (start_index_le_depth H) hi

theorem upperExcess_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.upperExcess e x y w n i = 0 := by
  unfold ExceptionRate.upperExcess
  rw [p_eq_zero H hi, upperTerm_eq_zero H hi, ackermannBound_eq_zero H hi]
  norm_num

theorem lowerExcess_eq_zero (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ExceptionRate.lowerExcess e x y w n i = 0 := by
  unfold ExceptionRate.lowerExcess
  rw [q_eq_zero H hi, lowerTerm_eq_zero H hi, ackermannBound_eq_zero H hi]
  norm_num

theorem p_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    ExceptionRate.p e x y w n (i + 1) ≤ ExceptionRate.p e x y w n i :=
  (ExceptionRate.cumulative_bounds_and_interlacing H i).2.2.2.trans (ExceptionRate.cumulative_bounds_and_interlacing H i).2.1

theorem q_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    ExceptionRate.q e x y w n (i + 1) ≤ ExceptionRate.q e x y w n i :=
  (ExceptionRate.cumulative_bounds_and_interlacing H (i + 1)).2.1.trans (ExceptionRate.cumulative_bounds_and_interlacing H i).2.2.2

theorem upperProfile_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    ExceptionRate.upperProfile2 e x y w n (i + 1) ≤ ExceptionRate.upperProfile2 e x y w n i :=
  (ExceptionRate.profile_half_bounds_and_interlacing H i (by omega)).2.2.2.trans (ExceptionRate.profile_half_bounds_and_interlacing H i (by omega)).2.2.1

theorem lowerProfile_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    ExceptionRate.lowerProfile e x y w n (i + 1) ≤ ExceptionRate.lowerProfile e x y w n i :=
  (ExceptionRate.profile_half_bounds_and_interlacing H (i + 1) hi).2.2.1.trans (ExceptionRate.profile_half_bounds_and_interlacing H i (by omega)).2.2.2

theorem aPrime_le_bound (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ExceptionRate.a' e x y w n i ≤ S + 1 + n := by
  have h := ExceptionRate.cumulative_bounds_and_interlacing H i
  unfold ExceptionRate.a'
  linarith [hS i]

theorem upperProfile_le_aPrime (i : ℕ) : ExceptionRate.upperProfile2 e x y w n i ≤ ExceptionRate.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem stage_le_bound2 (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.nonneg5 0, hS 0]

theorem bound_nonneg7 (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.nonneg5 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem upperProfile_le_bound (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ExceptionRate.upperProfile2 e x y w n i ≤ S + 1 + n :=
  (upperProfile_le_aPrime i).trans (aPrime_le_bound H hS i)

theorem upperExcess_succ_le_max (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    ExceptionRate.upperExcess e x y w n (i + 1) ≤ max (ExceptionRate.upperExcess e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (ExceptionRate.profile_pos_parts_eq_excesses H (i + 1) hi).1, ← (ExceptionRate.profile_pos_parts_eq_excesses H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (upperProfile_succ_le H hi) _) le_rfl)
  · rw [upperExcess_eq_zero H hi]
    exact le_max_right _ _

theorem lowerExcess_succ_le_max (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    ExceptionRate.lowerExcess e x y w n (i + 1) ≤ max (ExceptionRate.lowerExcess e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (ExceptionRate.profile_pos_parts_eq_excesses H (i + 1) hi).2, ← (ExceptionRate.profile_pos_parts_eq_excesses H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (lowerProfile_succ_le H hi) _) le_rfl)
  · rw [lowerExcess_eq_zero H hi]
    exact le_max_right _ _

theorem upperExcess_le_bound (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ExceptionRate.upperExcess e x y w n i ≤ S + 1 + n := by
  have h0 := stage_le_bound2 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (ExceptionRate.profile_pos_parts_eq_excesses H i hi).1]
    have h1 := upperProfile_le_bound H hS i
    unfold ExceptionRate.exceptionRateNNReal
    exact max_le (by linarith [H.tPowInvPos]) (bound_nonneg7 H hS)
  · rw [upperExcess_eq_zero H hi]
    exact bound_nonneg7 H hS

theorem lowerExcess_le_bound (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ExceptionRate.lowerExcess e x y w n i ≤ S + 1 + n := by
  have h0 := stage_le_bound2 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (ExceptionRate.profile_pos_parts_eq_excesses H i hi).2]
    have h1 := upperProfile_le_bound H hS i
    have h2 := (ExceptionRate.profile_half_bounds_and_interlacing H i hi).2.2.1
    unfold ExceptionRate.exceptionRateNNReal
    exact max_le (by linarith [H.tPowInvPos]) (bound_nonneg7 H hS)
  · rw [lowerExcess_eq_zero H hi]
    exact bound_nonneg7 H hS

theorem shifted_upperProfile_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ExceptionRate.upperProfile2 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then ExceptionRate.upperProfile2 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [upperProfile_succ_le H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem shifted_lowerProfile_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ExceptionRate.lowerProfile e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then ExceptionRate.lowerProfile e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [lowerProfile_succ_le H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem cPrime_succ_le_max (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ExceptionRate.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then ExceptionRate.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold ExceptionRate.c'
    exact le_max_of_le_left (by linarith [p_succ_le H i, H.antitone3 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem truncated_aPrime_succ_le (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then ExceptionRate.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then ExceptionRate.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold ExceptionRate.a'
    exact le_max_of_le_left (by linarith [q_succ_le H i, H.antitone3 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem shifted_upperProfile_le_bound (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ExceptionRate.upperProfile2 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := stage_le_bound2 H hS
  split_ifs with hi
  · linarith [upperProfile_le_bound H hS i]
  · exact bound_nonneg7 H hS

theorem shifted_lowerProfile_le_bound (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ExceptionRate.lowerProfile e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := stage_le_bound2 H hS
  split_ifs with hi
  · linarith [upperProfile_le_bound H hS i, (ExceptionRate.profile_half_bounds_and_interlacing H i hi).2.2.1]
  · exact bound_nonneg7 H hS

theorem cPrime_le_add (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ExceptionRate.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := stage_le_bound2 H hS
  split_ifs with hi
  · unfold ExceptionRate.c'
    linarith [hS i, (ExceptionRate.cumulative_bounds_and_interlacing H i).2.2.1]
  · exact bound_nonneg7 H hS

theorem aPrime_le_add (H : ExceptionRate.satisfiesStageHypotheses e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then ExceptionRate.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := stage_le_bound2 H hS
  split_ifs with hi
  · exact aPrime_le_bound H hS i
  · exact bound_nonneg7 H hS

end Point

end ZeroEstimates.BarrierStageProfiles
