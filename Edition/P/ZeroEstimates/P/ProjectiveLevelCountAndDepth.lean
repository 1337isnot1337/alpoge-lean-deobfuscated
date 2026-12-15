/- Reading edition
P.M37907 · How does a count of indices recover the depth up to 6μ?

Let m = 4(B₁ + 1), let W(i) be the weighted sum of iterates at position i (P.M38359) and E(v, μ) the
support envelope (P.M39226). For a level c, K = `aboveThresholdCount B₁ c μ` (source line 13) is the
number of i with 0 ≤ i < m and c < W(i). The level bound L = max(1, K) is
`importedProjectiveLevelBound B₁ c μ` (15).

Since W is nonincreasing in i, the counted indices are exactly 0, …, K − 1 (17–45). If c ≥ 0 and
μ > 0, then W(j) ≤ c for every j ≥ K (47–60). For j ≥ m this holds because W(j) = 0.

Main comparison, for B₁ ≥ 2, c ≥ 0 and μ > 0:
  `depth m c μ` ≤ μL ≤ `depth m c μ` + 6μ.
· Left side (88–100). If μL were smaller than the depth, then c < E(Lμ, μ) by P.M14348. But
  E(Lμ, μ) ≤ W(L) by P.M41275, and W(L) ≤ c.
· Right side (66–86, 102–114). If K ≥ 7, then i = K − 1 is at least 6 and
  c < W(K − 1) ≤ E((K − 6)μ, μ) by P.M41275. By P.M14348, (K − 6)μ is at most the depth. If K ≤ 6,
  then μL ≤ 6μ already. So the 6 is the shift 5 in the comparison of W with E, plus 1 because the
  last counted index is K − 1.

Further facts.
· L is nonincreasing in μ, for every c (116–123).
· If c ≥ 0 and μ ≥ m/3, then W = 0 and L = 1 (125–133).
· If c ≥ 0 and μ > 0, then L ≤ m/8 + 3, because W(i) = 0 for i ≥ m/8 + 2 (135–165).

P.M61043 sums L over a grid of levels c.
-/

module
public import P.ZeroEstimates.E.EnvelopeComparisonByIntegrationBands
public import P.ZeroEstimates.E.EnvelopeSuperlevelDepth

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration MeasureTheory Set
open scoped ENNReal

def aboveThresholdCount (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (rectangleScale B₁)).filter fun i => c < weightedIterateProfile B₁ μ i).card

def importedProjectiveLevelBound (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (aboveThresholdCount B₁ c μ)

theorem threshold_lt_of_lt_count {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < aboveThresholdCount B₁ c μ) :
    c < weightedIterateProfile B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (rectangleScale B₁)).filter (fun j => c < weightedIterateProfile B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (weightedIterateProfile_antitone B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hCardLeI : aboveThresholdCount B₁ c μ ≤ i := hcard
  omega

theorem lt_count_of_threshold_lt {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < rectangleScale B₁)
    (h : c < weightedIterateProfile B₁ μ i) : i < aboveThresholdCount B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (rectangleScale B₁)).filter (fun j => c < weightedIterateProfile B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (weightedIterateProfile_antitone B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hCardLeI : i + 1 ≤ aboveThresholdCount B₁ c μ := hcard
  omega

theorem le_threshold_of_count_le {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : aboveThresholdCount B₁ c μ ≤ j) : weightedIterateProfile B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (rectangleScale B₁) with hjm | hjm
  · have hCardLeI := lt_count_of_threshold_lt hjm hlt
    omega
  · have h4 : 4 ≤ rectangleScale B₁ := by unfold rectangleScale; omega
    have hJLower : (rectangleScale B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ rectangleScale B₁ := by exact_mod_cast h4
      have b : (rectangleScale B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [weightedIterateProfile_zero_of_index_ge hμ                  hJLower] at hlt
    linarith

theorem level_range_cast_pos (B₁ : ℕ) : (0 : ℝ) < rectangleScale B₁ := by
  have h : 0 < rectangleScale B₁ := by unfold rectangleScale; omega
  exact_mod_cast h

theorem mul_count_le_depth_add_six_mul {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * aboveThresholdCount B₁ c μ ≤ depth (rectangleScale B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (rectangleScale B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (aboveThresholdCount B₁ c μ) 6 with hk | hk
  · have h6 : (aboveThresholdCount B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left h6 hμ.le
    linarith
  · have hPredGeSix : 6 ≤ aboveThresholdCount B₁ c μ - 1 := by omega
    have hW : c < weightedIterateProfile B₁ μ (aboveThresholdCount B₁ c     μ - 1) := threshold_lt_of_lt_count (by omega)
    have hPredValuePos : 0 < weightedIterateProfile B₁ μ (aboveThresholdCount B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (weightedIterateProfile B₁ μ (aboveThresholdCount B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff hPredValuePos).2 hW
    have h2 := profile_le_envelope_sub_five hB₁ hμ hPredGeSix
    have hcast : ((aboveThresholdCount B₁ c μ - 1 : ℕ) :     ℝ) = (aboveThresholdCount B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have h6 : (6 : ℝ) ≤ ((aboveThresholdCount B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast hPredGeSix
    have hWitness : 0 < (((aboveThresholdCount B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := le_depth_of_lt_supportEnvelope (level_range_cast_pos                  B₁) hWitness (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem depth_le_mul_level_bound {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (rectangleScale B₁) c μ ≤ μ * importedProjectiveLevelBound B₁ c μ := by
  have hL : 1 ≤ importedProjectiveLevelBound B₁ c μ := le_max_left _ _
  have hW : weightedIterateProfile B₁ μ (importedProjectiveLevelBound B₁ c μ) ≤ c := le_threshold_of_count_le hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ importedProjectiveLevelBound B₁ c μ := by exact_mod_cast hL
  have hWitness : 0 < (importedProjectiveLevelBound B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := lt_supportEnvelope_of_lt_depth (level_range_cast_pos B₁) hWitness (by linarith)
  have h2 := envelope_le_profile_same_index hB₁ hμ hL
  have h3 : ENNReal.ofReal (weightedIterateProfile B₁ μ (importedProjectiveLevelBound B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem mul_level_bound_le_depth_add_six_mul {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * importedProjectiveLevelBound B₁ c μ ≤ depth (rectangleScale B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (rectangleScale B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (aboveThresholdCount B₁ c μ) with h0 | hpos
  · have hl : importedProjectiveLevelBound B₁ c μ = 1 := by simp [importedProjectiveLevelBound, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : importedProjectiveLevelBound B₁ c μ = aboveThresholdCount B₁ c μ := by
      unfold importedProjectiveLevelBound
      exact max_eq_right hpos
    rw [hl]
    exact mul_count_le_depth_add_six_mul hB₁ hc hμ

theorem level_bound_antitone (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => importedProjectiveLevelBound B₁ c μ := by
  intro μ μ' h
  show max 1 (aboveThresholdCount B₁ c μ') ≤ max 1 (aboveThresholdCount B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (weightedIterateProfile_antitone_mu B₁ i h)⟩

theorem level_bound_eq_one_of_large_mu {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (rectangleScale B₁ : ℝ) / 3 ≤ μ) :
    importedProjectiveLevelBound B₁ c μ = 1 := by
  have h0 : aboveThresholdCount B₁ c μ = 0 := by
    unfold aboveThresholdCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [weightedIterateProfile_zero_of_mu_ge hμ i]
    exact not_lt.mpr hc
  simp [importedProjectiveLevelBound, h0]

theorem projective_bound_le_discr_factor {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (importedProjectiveLevelBound B₁ c μ : ℝ) ≤ (rectangleScale B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (rectangleScale B₁)).filter (fun i => c < weightedIterateProfile B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have hIUpper : (i : ℝ) < (rectangleScale B₁ : ℝ) / 8 + 2 := by
      by_contra hSumLe23
      push_neg at hSumLe23
      have h0 := weightedIterateProfile_zero_of_index_ge hμ hSumLe23
      rw [h0] at hi
      linarith [hi.2]
    have hw : (rectangleScale B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold rectangleScale; push_cast; ring
    rw [hw] at hIUpper
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have hIndexLeHalf : aboveThresholdCount B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have hLevelBoundLeHalf : importedProjectiveLevelBound B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold importedProjectiveLevelBound
    exact max_le (by omega) hIndexLeHalf
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (importedProjectiveLevelBound B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hLevelBoundLeHalf
  have hw : (rectangleScale B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold rectangleScale; push_cast; ring
  rw [hw]
  have hCastHalfEq : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end ZeroEstimates.RectangleRepresentation
