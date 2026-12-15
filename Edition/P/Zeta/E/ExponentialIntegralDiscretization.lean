/- Reading edition
Partitions the integration range into flat and gap log-intervals, bounds finite indicator
sums over intervals, and discretizes an exponential-weighted quadratic integral into a
finite flat-level sum plus error terms.
-/

module
public import P.Zeta.F.FlattenedBandProfiles
public import P.Zeta.L.LogarithmicBlockProfileApproximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.IntegralDiscretization

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def flatInterval (E : ZeroDensityData2 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth))) (Real.log (a₀ / E.bandScale j))

def gapInterval (E : ZeroDensityData2 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.bandScale j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)))

open Classical in
def jumpHitIndices (E : ZeroDensityData2 L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.index7).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ v ∧ v ≤ Real.log (a₀ / E.bandScale j)

theorem card_jumpHitIndices_le (E : ZeroDensityData2 L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (jumpHitIndices E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ v ∧ v ≤ Real.log (a₀ / E.bandScale j) then hj.choose else 0)
    ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [dif_pos hj']
    exact hj'.choose_spec.1
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj').2
    simp only [dif_pos h1, dif_pos h2] at he
    have s1 := h1.choose_spec.2
    have s2 := h2.choose_spec.2
    rw [he] at s1
    exact LogBlockApproximation.log_block_index_unique E ha s1.1 s1.2 s2.1 s2.2

theorem interval_integrable_of_measurable_bounded2 {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem intervalIntegrable_sum_indicator {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine interval_integrable_of_measurable_bounded2 (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem integral_indicator_Ico_le {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..l, (Set.Ico a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  rw [intervalIntegral.integral_of_le hl, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  have hmeas : (MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b) ≤ ENNReal.ofReal (b - a) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans Real.volume_Ico.le
  have h1 := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) hmeas
  calc _ = ((MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b)).toReal * c := rfl
    _ ≤ (b - a) * c := mul_le_mul_of_nonneg_right h1 hc
    _ = c * (b - a) := mul_comm _ _

theorem integral_sum_indicator_Ico_le {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => interval_integrable_of_measurable_bounded2 (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => integral_indicator_Ico_le hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem pointwise_formula {E : ZeroDensityData2 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.AdmissibleSplitting a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ => E.bandScale j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.index7, (gapInterval E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.haZeroPos2
  have hErrorNonneg19 : 0 ≤ S k τ u := h.nonneg k τ u
  have hSLeN : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := hnNonneg.trans hnr
  have hQuadNonneg : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg hErrorNonneg19 (sub_nonneg.2 this)]
  have hLeRN : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left hSLeN hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  have hNOneEtaPos : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have hProductNonneg7 : 0 ≤ r * n * a₀ := by positivity
  have hLevelPos : ∀ j, 0 < E.bandScale j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.bandScale j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast ZeroDensityData2.comparison_of_pointwise_bound h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (hLevelPos j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ => E.bandScale j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have hSelectedSumNonneg : 0 ≤ ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hProductNonneg7) _
  have hRangeSumNonneg : 0 ≤ ∑ j ∈ Finset.range E.index7, (gapInterval E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hProductNonneg7) _
  have hErrorTermNonneg : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hLeRN he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨hSuppLower, hSuppBound⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have hDecayLeBase : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have hLogDecayRatio : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.bandScale j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    LogBlockApproximation.log_div_block_start E ha
  have hlo : ∀ j, Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.bandWidth := LogBlockApproximation.log_div_block_right_endpoint E ha
  have hLogDecay : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := hLogDecay ▸ Real.log_lt_log hβ hSuppLower
  have h3 : a₀ * Real.exp (-u) ≤ E.bandScale E.index7 := hSuppBound.trans (LogBlockApproximation.threshold_mono2 E (Nat.sub_le _ _))
  have h5 : Real.log (E.bandScale E.index7) = Real.log E.g.β + E.index7 * E.N₁ * E.g.η := by
    unfold ZeroDensityData2.bandScale
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.index7 * E.N₁ * E.g.η := hLogDecay ▸ h5 ▸ Real.log_le_log hμ0 h3
  have hLogRatioPos : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) hNOneEtaPos
  have hLogRatioLeCount : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.index7 := by
    rw [div_le_iff₀ hNOneEtaPos]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hLogRatioPos).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have hJLtLogRatio : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one hLogRatioPos.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have hLogRatioLeSucc : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have hJLtCount : j < E.index7 := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.index7 := Nat.ceil_le.2 hLogRatioLeCount
    omega
  have hu1 : u < Real.log (a₀ / E.bandScale j) := by
    have := (lt_div_iff₀ hNOneEtaPos).1 hJLtLogRatio
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.bandScale j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ hNOneEtaPos).1 hLogRatioLeSucc
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ u
  · have hPc : u ∈ flatInterval E a₀ j := ⟨hlj, hu1⟩
    have hLevelJPos := hLevelPos j
    have hLevelLtDecay : E.bandScale j < a₀ * Real.exp (-u) := by
      have h6 := (Real.lt_log_iff_exp_lt (div_pos ha hLevelJPos)).1 hu1
      rw [lt_div_iff₀ hLevelJPos] at h6
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have hExpUpper3 : a₀ * Real.exp (-u) ≤ E.bandScale j * Real.exp E.bandWidth := by
      have h6 := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at h6
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have hDecayMemInterval : a₀ * Real.exp (-u) ∈ E.bandSet j := by
      rw [LogBlockApproximation.block_index_unique E j]
      exact ⟨hLevelLtDecay, hExpUpper3⟩
    by_cases hb : j ∈ jumpHitIndices E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (flatInterval E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hProductNonneg7) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have hSetOutsideLogInterval : ∀ v ∈ s, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 hJLtCount, v, hvs, hc.1, hc.2⟩)
      have hconst := LogBlockApproximation.constant_on_block_of_avoids_breaks E ha (hs k) hSetOutsideLogInterval hDecayMemInterval
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        LogBlockApproximation.blockInfScheme_eq_of_constant (fun τ' u' => h.nat k τ' u') hDecayMemInterval hconst
      rw [hLogDecayRatio] at hF
      have hlen0 : 0 ≤ E.bandWidth := by unfold ZeroDensityData2.bandWidth; exact mul_nonneg (by linarith) hη.le
      have hStepLe6 : E.bandWidth ≤ (E.N₁ : ℝ) * E.g.η := by unfold ZeroDensityData2.bandWidth; linarith
      have hDecayGapLe : a₀ * Real.exp (-u) - E.bandScale j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.bandScale j := div_pos hμ0 hLevelJPos
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.bandScale j) ≤ E.bandWidth := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hLevelJPos]
          linarith
        rw [inv_div] at g1
        have hDecayGapFactor : a₀ * Real.exp (-u) - E.bandScale j = a₀ * Real.exp (-u) * (1 - E.bandScale j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [hDecayGapFactor]
        calc a₀ * Real.exp (-u) * (1 - E.bandScale j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.bandWidth :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul hDecayLeBase hStepLe6 hlen0 ha.le
      have hWeightedFlatTerm : E.bandScale j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ =>
          E.bandScale j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (flatInterval E a₀ j').indicator (fun _ => E.bandScale j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 hJLtCount)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at hWeightedFlatTerm
      have hWeightedQuadraticEq : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.bandScale j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.bandScale j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have hGapMulQuadraticLe : (a₀ * Real.exp (-u) - E.bandScale j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul hDecayGapLe hLeRN hQuadNonneg (by positivity)
      have hLevelMulQuadraticLe : E.bandScale j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.bandScale j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hLevelJPos.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ gapInterval E a₀ j := by
      simp only [gapInterval, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.index7, (gapInterval E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (gapInterval E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => hProductNonneg7) _) (Finset.mem_range.2 hJLtCount)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem leadingCoeffSpace_le_intStep {E : ZeroDensityData2 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.AdmissibleSplitting a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.index7, E.bandWidth * E.bandScale j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.bandWidth + E.index7 * E.g.η) := by
  classical
  obtain ⟨s, hCardS, hs⟩ := h.boundedBreakpoints τ
  have ha := h.haZeroPos2
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := hnNonneg.trans hnr
  have hProductNonneg7 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hη := E.g.etaPos
  have hlen0 : 0 ≤ E.bandWidth := by unfold ZeroDensityData2.bandWidth; exact mul_nonneg (by linarith) hη.le
  have hB : ((jumpHitIndices E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (card_jumpHitIndices_le E ha s).trans hCardS
  have hlo : ∀ j, Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) = Real.log (a₀ / E.bandScale j) - E.bandWidth := by
    intro j
    rw [LogBlockApproximation.log_div_block_right_endpoint E ha, LogBlockApproximation.log_div_block_start E ha]
  have hψ : ∀ j, 0 ≤ E.bandScale j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast ZeroDensityData2.comparison_of_pointwise_bound h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.betaPos (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine interval_integrable_of_measurable_bounded2 (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have hErrorNonneg19 : 0 ≤ S k τ u := h.nonneg k τ u
    have hSLeN : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have hQuadNonneg : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg hErrorNonneg19 (sub_nonneg.2 this)]
    have hLeRN : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left hSLeN hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hLeRN he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have hRangeIndicatorSum := intervalIntegrable_sum_indicator (Finset.range E.index7) (flatInterval E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.bandScale j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have hSelectedIndicatorSum := intervalIntegrable_sum_indicator (jumpHitIndices E a₀ s) (flatInterval E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have hOtherIndicatorSum := intervalIntegrable_sum_indicator (Finset.range E.index7) (gapInterval E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have hConstIntegrable : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have hWeightedSumIntegrable3 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ => E.bandScale j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := hRangeIndicatorSum.add hSelectedIndicatorSum
  have hWeightedSumIntegrable : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ => E.bandScale j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.index7, (gapInterval E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    hWeightedSumIntegrable3.add hOtherIndicatorSum
  have hWeightedSumIntegrable2 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ => E.bandScale j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.index7, (gapInterval E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := hWeightedSumIntegrable.add hConstIntegrable
  have hWeightedSumIntegral : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.index7, (flatInterval E a₀ j).indicator (fun _ => E.bandScale j *
               (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.index7, E.bandWidth * E.bandScale j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (integral_sum_indicator_Ico_le (Finset.range E.index7) (fun j => Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)))
      (fun j => Real.log (a₀ / E.bandScale j)) (fun j => E.bandScale j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have hSelectedIntegralLe : ∫ u in (0 : ℝ)..l, ∑ j ∈ jumpHitIndices E a₀ s, (flatInterval E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.bandWidth) := by
    refine (integral_sum_indicator_Ico_le (jumpHitIndices E a₀ s) (fun j => Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)))
      (fun j => Real.log (a₀ / E.bandScale j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => hProductNonneg7) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.bandScale j) -
      Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth))) = r * n * a₀ * E.bandWidth by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have hOtherIntegralLe : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.index7, (gapInterval E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.index7 * (r * n * a₀ * E.g.η) := by
    refine (integral_sum_indicator_Ico_le (Finset.range E.index7) (fun j => Real.log (a₀ / E.bandScale j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold ZeroDensityData2.bandWidth; linarith) (fun _ => hProductNonneg7) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) -
      (Real.log (a₀ / E.bandScale j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold ZeroDensityData2.bandWidth; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint hWeightedSumIntegrable2 fun u hu => pointwise_formula h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add hWeightedSumIntegrable hConstIntegrable, intervalIntegral.integral_add hWeightedSumIntegrable3 hOtherIndicatorSum,
    intervalIntegral.integral_add hRangeIndicatorSum hSelectedIndicatorSum, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, hWeightedSumIntegral, hSelectedIntegralLe, hOtherIntegralLe]

end ZetaTheory.IntegralDiscretization

end
