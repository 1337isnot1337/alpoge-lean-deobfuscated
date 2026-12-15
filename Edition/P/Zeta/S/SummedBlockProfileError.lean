/- Reading edition
Bounds the total squared discrepancy between integer threshold profiles and their block
infimum approximations using a common breakpoint count and a uniform bound on their sum.
-/

module

public import P.Zeta.L.LogarithmicBlockProfileApproximation
public import P.Zeta.S.ShiftedLogStepFunctionIntegrability

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ZetaTheory.LogBlockApproximation

open ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_level_set_error_le (E : ZeroDensityData2 L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (hNatValued : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (hRangeBound4 : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.bandScale (E.index7 - E.m₁))
    (hExistsBreakpoints : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, energyDistanceSq m (fun τ => logThresholdProfile a₀ (S k τ)) (E.weightLevelSet (blockInfScheme E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.index7 * E.g.η + J * (E.bandWidth + 2 * E.g.η)) := by
  classical
  choose s hs hConstAwayBreakpoints using hExistsBreakpoints
  have hβ := E.g.betaPos
  have hη := E.g.etaPos
  have hNonneg2 : 0 ≤ E.bandWidth := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
    linarith) hη.le
  have hpos : ∀ j, 0 < E.bandScale j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (logThresholdProfile a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.bandScale E.index7 := by
    intro k τ d μ hNonzero
    have hμ : 0 < μ := by
      by_contra hle
      apply hNonzero
      unfold logThresholdProfile
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [logThresholdProfile_of_pos hμ] at hNonzero
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply hNonzero
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have hExpNegLogRatio : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [hExpNegLogRatio] at h1 h2
    exact ⟨h1, h2.trans (LogBlockApproximation.threshold_mono2 E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.bandScale E.index7 := by
    intro k τ d μ hNonzero
    by_cases hμ : ∃ j < E.index7, μ ∈ E.bandSet j
    · obtain ⟨j, hj, hMuSpec10⟩ := hμ
      exact LogBlockApproximation.block_subset_cover_interval E hj hMuSpec10
    · push_neg at hμ
      exact absurd (LogBlockApproximation.weightLevelSet_zero_off_blocks E _ τ d hμ) hNonzero
  have hBounds : ∀ k τ d μ, 0 ≤ (logThresholdProfile a₀ (S k τ) d μ : ℝ) ∧ (logThresholdProfile a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold logThresholdProfile
    split_ifs <;> simp
  have hLevelBounds : ∀ k τ d μ, 0 ≤ (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ) ∧
      (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.index7, μ ∈ E.bandSet j
    · obtain ⟨j, hj, hMuSpec10⟩ := hμ
      rw [LogBlockApproximation.weightLevelSet_on_block E _ τ d hj hMuSpec10]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [LogBlockApproximation.weightLevelSet_zero_off_blocks E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have hMeas : ∀ k τ d, AEStronglyMeasurable (fun μ => (logThresholdProfile a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (aestronglyMeasurable_shifted_log_comp (b := 0) ha (hConstAwayBreakpoints τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [logThresholdProfile_of_pos hμ]
  have hLevelMeas : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.index7,
      (if d < blockInfScheme E a₀ (S k) τ j then (E.bandSet j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < blockInfScheme E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (LogBlockApproximation.measurable_set_block2 E j)
    · simp only [hd, if_false]
      exact measurable_const
  have hIntegrable : ∀ k τ d, IntegrableOn (fun μ => (logThresholdProfile a₀ (S k τ) d μ : ℝ) * logThresholdProfile a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => integrable_on_mul_div_of_support_in_ioc hβ (hMeas k τ d) (hMeas k τ d)
        (fun μ => habs _ (hBounds k τ d μ)) (fun μ => habs _ (hBounds k τ d μ)) (hAs k τ d)
  have hLevelIntegrable : ∀ k τ d, IntegrableOn (fun μ => (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ) *
      E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_on_mul_div_of_support_in_ioc hβ (hLevelMeas k τ d)
        (hLevelMeas k τ d) (fun μ => habs _ (hLevelBounds k τ d μ)) (fun μ => habs _ (hLevelBounds k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (logThresholdProfile a₀ (S k τ) d μ : ℝ) *
      E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_on_mul_div_of_support_in_ioc hβ (hMeas k τ d)
        (hLevelMeas k τ d) (fun μ => habs _ (hBounds k τ d μ)) (fun μ => habs _ (hLevelBounds k τ d μ)) (hAs k τ d)
  have hDiffIntegrable : ∀ k τ d, IntegrableOn (fun μ => ((logThresholdProfile a₀ (S k τ) d μ : ℝ) -
      E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((hIntegrable k τ d).add (hLevelIntegrable k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.index7).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale j) < v) with hGood
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.bandScale E.index7)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have hRIntegrable : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((integrable_indicator_div hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (integrable_indicator_div (hpos j)).const_mul _)
  have hSumEq : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.bandScale E.index7)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.bandSet j₀
      · obtain ⟨j₀, hj0Mem, hMuSpec10⟩ := hg
        have hjZeroLtDepth : j₀ < E.index7 := Finset.mem_range.1 (Finset.mem_filter.1 hj0Mem).1
        have hj0Prop := (Finset.mem_filter.1 hj0Mem).2
        have hDiffZero : ∀ k d, ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [logThresholdProfile_of_pos hμ0, LogBlockApproximation.weightLevelSet_on_block E _ τ d hjZeroLtDepth hMuSpec10]
          have hc := blockInfScheme_eq_of_constant (a₀ := a₀) (hNatValued k) hMuSpec10 (LogBlockApproximation.constant_on_block_of_avoids_breaks E ha (hConstAwayBreakpoints τ k) hj0Prop hMuSpec10)
          rw [← hc]
          by_cases hd : d < blockInfScheme E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [hDiffZero k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.bandScale E.index7) := LogBlockApproximation.block_subset_cover_interval E hjZeroLtDepth hMuSpec10
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← LogBlockApproximation.block_index_unique E, Set.indicator_of_mem hMuSpec10, Pi.one_apply, mul_one]
          · intro j _ hNonzero
            rw [← LogBlockApproximation.block_index_unique E, Set.indicator_apply,
              if_neg (fun h' => hNonzero (LogBlockApproximation.block_index_eq_of_mem E h' hMuSpec10)), mul_zero]
          · intro h'
            exact absurd hj0Mem h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← LogBlockApproximation.block_index_unique E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.bandScale E.index7)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 ≤
              (logThresholdProfile a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ) ≤ logThresholdProfile a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.index7, μ ∈ E.bandSet j
              · obtain ⟨j, hj, hMuSpec10⟩ := hp
                rw [LogBlockApproximation.weightLevelSet_on_block E _ τ d hj hMuSpec10, logThresholdProfile_of_pos hμ0]
                have hf := blockInfScheme_le_value (a₀ := a₀) (hnn k) τ hMuSpec10
                by_cases hd : d < blockInfScheme E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [LogBlockApproximation.weightLevelSet_zero_off_blocks E _ τ d hp]
                exact (hBounds k τ d μ).1
            have hA := hBounds k τ d μ
            have hB := hLevelBounds k τ d μ
            set A := (logThresholdProfile a₀ (S k τ) d μ : ℝ)
            set B := (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (logThresholdProfile a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := hNatValued k τ (Real.log (a₀ / μ))
                simp only [logThresholdProfile_of_pos hμ0, hM]
                exact sum_range_ite_lt_le m M
            _ ≤ n := hRangeBound4 τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have hZero : (logThresholdProfile a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra hNonzero
            exact hmem (hAs k τ d μ hNonzero)
          have hB0 : (E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra hNonzero
            exact hmem (hBs k τ d μ hNonzero)
          rw [hZero, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.bandScale E.index7)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have hBetaLeEndpoint : E.g.β ≤ E.bandScale E.index7 :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.bandScale E.index7)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.index7 * E.N₁ * E.g.η := by
    rw [integral_indicator_div_eq_log_ratio hβ hBetaLeEndpoint]
    simp only [bandScale]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.bandWidth := by
    intro j
    rw [integral_indicator_div_eq_log_ratio (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp hNonneg2)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.index7 * E.N₁ * E.g.η) - (good τ).card * (n * E.bandWidth) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((integrable_indicator_div hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (integrable_indicator_div (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (integrable_indicator_div (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.index7 : ℝ) ≤ (good τ).card + J := by
    intro τ
    set badSet := (Finset.range E.index7).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale j) < v) with hBadCard
    have hsub : Finset.range E.index7 ⊆ good τ ∪ badSet := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨
          Real.log (a₀ / E.bandScale j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have hBadCardLeJ : badSet.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ badSet, ∃ v ∈ s τ, Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ v ∧
          v ≤ Real.log (a₀ / E.bandScale j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ v ∧ v ≤ Real.log (a₀ / E.bandScale j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have hj2 := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos hj2] at heq
        have c1 := he.choose_spec.2
        have c2 := hj2.choose_spec.2
        rw [← heq] at c2
        exact LogBlockApproximation.log_block_index_unique E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.index7 : ℕ) : ℝ) ≤ ((good τ).card + badSet.card : ℕ) := by exact_mod_cast h1
    have h3 : (badSet.card : ℝ) ≤ J := by exact_mod_cast hBadCardLeJ
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, energyDistanceSq m (fun τ => logThresholdProfile a₀ (S k τ)) (E.weightLevelSet (blockInfScheme E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => profile_gap_eq_sum_integral_sq m _ _ (hIntegrable k) (hLevelIntegrable k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((logThresholdProfile a₀ (S k τ) d μ : ℝ) - E.weightLevelSet (blockInfScheme E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => hDiffIntegrable k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => hDiffIntegrable k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => hDiffIntegrable k τ d)
          (hRIntegrable τ) measurableSet_Ioi (hSumEq τ)
    _ ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, (n : ℝ) * (E.index7 * E.g.η + J * (E.bandWidth + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.bandWidth = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.index7 : ℝ) - (good τ).card) * E.bandWidth ≤ J * E.bandWidth :=
          mul_le_mul_of_nonneg_right (by linarith) hNonneg2
        have h3 : (n : ℝ) * (E.index7 * E.N₁ * E.g.η) - (good τ).card * (n * E.bandWidth) =
            n * (E.index7 * E.g.η) + n * (((E.index7 : ℝ) - (good τ).card) * E.bandWidth) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ZetaTheory.LogBlockApproximation
