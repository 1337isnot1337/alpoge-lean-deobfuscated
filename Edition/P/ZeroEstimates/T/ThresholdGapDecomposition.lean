/- Reading edition
Derives the initial excess formula and combines a threshold saturation criterion with
scalar inequalities to evaluate the positive part of the truncated gap.
-/

module
public import P.ZeroEstimates.T.ThresholdMidpointIdentities

@[expose] public section

noncomputable section
namespace ZeroEstimates.ExceptionRate

open scoped BigOperators

variable {e al lamShift : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace MidpointEstimates

theorem raw_upper_zero_pos_part_eq_excess (h : satisfiesStageHypotheses e al lamShift ω n i₀) : max (a' e al lamShift ω n 0 - exceptionRateNNReal e) 0 = upperExcess e al lamShift ω n 0 := by
  have hq := partial_sum_nonneg h 0
  have hw := h.nonneg5 0
  have he := h.power_bound
  have hg := le_max_right (indicatorWeight al lamShift) 0
  have hTPos4 : T e al lamShift ω 0 = min ((1 - max (indicatorWeight al lamShift) 0) / 2) (ω 0 + 1 - exceptionRateNNReal e) := by
    rw [← threshold_cap_eq_half_one_sub_max]
    rfl
  unfold upperExcess p tau2 scaledThreshold ThresholdIteration.upperThreshold2 ThresholdIteration.shiftedProfile2
  rw [if_pos rfl, hTPos4]
  unfold a' exceptionRateNNReal
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al lamShift ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (indicatorWeight al lamShift) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (indicatorWeight al lamShift) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (indicatorWeight al lamShift) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (indicatorWeight al lamShift) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (indicatorWeight al lamShift) 0 + ω 0) / 2 - e)]
    ring

theorem gamma_pos_and_T_eq_of_average_gap (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hb : sideLength3 e ω i < scaledThreshold e al lamShift ω i) :
    0 < indicatorWeight al lamShift ∧ T e al lamShift ω i = 1 - al + lamShift := by
  have hY : 0 ≤ sideLength3 e ω i := le_max_right _ _
  have hX : 0 < (ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i + ω i) / 2 - e := by
    have h1 : 0 < scaledThreshold e al lamShift ω i := hY.trans_lt hb
    unfold scaledThreshold ThresholdIteration.upperThreshold2 at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i + ω i := by linarith
  have he := h.tPowInvPos
  have hg : 0 < indicatorWeight al lamShift := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.hOmegaStep j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.zero_of_ge _ (Nat.le_add_left i₀ j)).le)
        (h.nonneg5 j)
    have hp : ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i = 0 := by
      unfold ThresholdIteration.shiftedProfile2
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have hTEq : thresholdCap al lamShift = 1 - al + lamShift := by
    rw [threshold_cap_eq_half_one_sub_max, max_eq_left hg.le]
    unfold indicatorWeight
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - indicatorWeight al lamShift / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold ThresholdIteration.shiftedProfile2 at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold ThresholdIteration.shiftedProfile2 at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.antitone3 (Nat.zero_le j)
      have := h.antitone3 (Nat.zero_le (j + 1))
      linarith
  have hTPos4 : T e al lamShift ω 0 = 1 - al + lamShift := by
    have h1 : thresholdCap al lamShift ≤ ω 0 + 1 - exceptionRateNNReal e := by
      rw [hTEq]
      unfold indicatorWeight at h0
      unfold exceptionRateNNReal
      linarith
    simp only [T]
    rw [min_eq_left h1, hTEq]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold ThresholdIteration.shiftedProfile2 at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.antitone3 (show l ≤ j by omega)
    have := h.antitone3 (show l + 1 ≤ j + 1 by omega)
    linarith
  have hTEqOnPrefix : ∀ l, l ≤ i → T e al lamShift ω l = 1 - al + lamShift := by
    intro l
    induction l with
    | zero => exact fun _ => hTPos4
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al lamShift ω l ≤ T e al lamShift ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + lamShift := by
        have := h.al_le_one
        have := h.pos_twisted
        linarith
      rw [threshold_succ h l, min_eq_left h1, hc, max_eq_right h2]
  exact hTEqOnPrefix i le_rfl

theorem gap_eq_sum (i : ℕ) :
    d e al lamShift ω n i = tau2 e al lamShift ω i + 2 * cappedThreshold e al lamShift ω i + (scaledThreshold e al lamShift ω i - sideLength3 e ω i) := by
  unfold d upperExcess lowerExcess p
  ring

theorem scalar_gap_identity_and_tau_pos {T κ τ Δ al lamShift g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - lamShift < T ∧ κ = T) ∨ (T ≤ al - lamShift ∧ κ = min T lamShift))
    (hDeltaNonneg5 : 0 ≤ Δ) (hDeltaLeG : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * lamShift) 0)
    (hT : T ≤ 1 - al + lamShift) (hDist5 : 0 < Δ → T = 1 - al + lamShift) (hd : τ + 2 * κ + Δ ≤ 1) (hAlLeOne : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * lamShift) 0 = τ + Δ ∧
      (0 < τ → κ = lamShift ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have hTauLower : τ = 0 := by
      rw [hτ, hk]
      ring
    have hGNonpos : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have hDeltaZero : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [hTauLower]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T lamShift with hTCmp | hTCmp
    · have hk' : κ = T := by rw [hk, min_eq_left hTCmp]
      have hTauLower : τ = 0 := by
        rw [hτ, hk']
        ring
      have hTauKappaDeltaLe : τ + 2 * κ + Δ ≤ al := by
        rcases hDeltaNonneg5.lt_or_eq with hp | hz
        · have := hDist5 hp
          linarith
        · rw [hTauLower, hk', ← hz]
          linarith
      rw [min_eq_left hTauKappaDeltaLe]
      refine ⟨?_, fun ht => absurd ht (by rw [hTauLower]; exact lt_irrefl 0)⟩
      rcases hDeltaNonneg5.lt_or_eq with hp | hz
      · have := hDist5 hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = lamShift := by rw [hk, min_eq_right hTCmp.le]
      have hTauKappaDeltaLe : τ + 2 * κ + Δ  ≤ al := by
        rcases hDeltaNonneg5.lt_or_eq with hp | hz
        · have h1 := hDist5 hp
          have h2 : g = 2 * al      - 1 - 2 * lamShift := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left hTauKappaDeltaLe]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', hTauKappaDeltaLe⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem positive_part_eq (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hd : d e al lamShift ω n i ≤ 1) :
    max (2 * min (d e al lamShift ω n i) al - d e al lamShift ω n i - 2 * lamShift) 0 =
        tau2 e al lamShift ω i + (scaledThreshold e al lamShift ω i - sideLength3 e ω i) ∧
      (0 < tau2 e al lamShift ω i → cappedThreshold e al lamShift ω i = lamShift ∧ d e al lamShift ω n i ≤ al) := by
  rw [gap_eq_sum] at hd ⊢
  have hκ : (al - lamShift < T e al lamShift ω i ∧ cappedThreshold e al lamShift ω i = T e al lamShift ω i) ∨
      (T e al lamShift ω i ≤ al - lamShift ∧ cappedThreshold e al lamShift ω i = min (T e al lamShift ω i) lamShift) := by
    unfold cappedThreshold
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al lamShift ω i ≤ 1 - al + lamShift := by
    have := threshold_le_half h i
    have := le_max_left (indicatorWeight al lamShift) 0
    unfold indicatorWeight at *
    linarith
  exact scalar_gap_identity_and_tau_pos rfl hκ (sub_nonneg.mpr (average_interlacing h i).1) (average_gap_bounds h i).1 rfl hT
    (fun hp => (gamma_pos_and_T_eq_of_average_gap h i (by linarith)).2) hd h.al_le_one

end MidpointEstimates

end ZeroEstimates.ExceptionRate
