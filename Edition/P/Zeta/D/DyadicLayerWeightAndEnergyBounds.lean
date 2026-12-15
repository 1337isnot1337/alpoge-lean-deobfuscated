/- Reading edition
Shows that dyadic layers preserve grid bounds and recover scaled weights, then bounds the
weight and squared energy lost through binary rounding.
-/

module

public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZetaTheory.WeightedStepFiberCompatibility

variable {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {k₀ k₁ : ℤ}


private theorem withinBounds_of_monotone_map {Q : WeightSystem} (hQ : Q.withinBounds m k₀ k₁) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F) (h0 : F 0 = 0)
    (h1 : ∀ x, x ≤ 1 → F x ≤ 1) : WeightSystem.withinBounds (fun j k => F (Q j k)) m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hQ
  refine ⟨fun k => hF.comp_antitone (ha k), fun j k => h1 _ (hle j k), fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [hz j k hj, h0]
  · exact hs j k fun h => hNonzero (by simp only [h, h0])

theorem splitHalfWeights_withinBounds {P : σ → WeightSystem} (hP : ∀ α, (P α).withinBounds m k₀ k₁) (x : σ ⊕ σ) : (splitHalfWeights P x).withinBounds m k₀ k₁ := by
  cases x with
  | inl a =>
    refine withinBounds_of_monotone_map (F := fun t => 2 * min t (1 / 2)) (hP a) ?_ (by simp) ?_
    · intro s t hst
      exact mul_le_mul_right (min_le_min_right _ hst) _
    · intro t _
      calc 2 * min t (1 / 2) ≤ 2 * (1 / 2) := mul_le_mul_right (min_le_right _ _) _
        _ = 1 := by norm_num
  | inr a =>
    refine withinBounds_of_monotone_map (F := fun t => 2 * (t - 1 / 2)) (hP a) ?_ (by simp) ?_
    · intro s t hst
      exact mul_le_mul_right (tsub_le_tsub_right hst _) _
    · intro t ht
      calc 2 * (t - 1 / 2) ≤ 2 * (1 - 1 / 2) := mul_le_mul_right (tsub_le_tsub_right ht _) _
        _ = 1 := by
          rw [show (1 : ℝ≥0) - 1 / 2 = 1 / 2 by
            rw [tsub_eq_iff_eq_add_of_le (by norm_num)]; norm_num]
          norm_num

theorem dyadicLayers_withinBounds (h₀ : ℕ) {P : σ → WeightSystem} (hP : ∀ α, (P α).withinBounds m k₀ k₁) (x : σ × Fin (2 ^ h₀)) :
    (dyadicLayers h₀ P x).withinBounds m k₀ k₁ := by
  refine withinBounds_of_monotone_map (F := fun t => min 1 ((2 : ℝ≥0) ^ h₀ * t - ((x.2 : ℕ) : ℝ≥0))) (hP x.1) ?_ (by simp)
    (fun _ _ => min_le_left _ _)
  intro s t hst
  exact min_le_min_left _ (tsub_le_tsub_right (mul_le_mul_right hst _) _)

theorem binaryDyadicLayers_withinBounds (h₀ : ℕ) {P : σ → WeightSystem} (hP : ∀ α, (P α).withinBounds m k₀ k₁) (x : σ × Fin (2 ^ h₀)) :
    (binaryDyadicLayers h₀ P x).withinBounds m k₀ k₁ := by
  refine withinBounds_of_monotone_map (F := fun t => if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * t then 1 else 0) (hP x.1) ?_ ?_ ?_
  · intro s t hst
    dsimp only
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | skip
    exact absurd (h1.trans (mul_le_mul_right hst _)) h2
  · simp only [mul_zero]
    split_ifs with h
    · exact absurd h (not_le.2 (by positivity))
    · rfl
  · intro t _
    split_ifs <;> simp

theorem binaryDyadicLayers_le_dyadicLayers (h₀ : ℕ) (P : σ → WeightSystem) (x : σ × Fin (2 ^ h₀)) (j : ℕ) (k : ℤ) :
    binaryDyadicLayers h₀ P x j k ≤ dyadicLayers h₀ P x j k := by
  unfold binaryDyadicLayers dyadicLayers
  split_ifs with h
  · refine le_min le_rfl ?_
    rw [le_tsub_iff_right (le_trans (by simp) h)]
    rwa [add_comm]
  · exact bot_le

private theorem sum_capped_sub_eq_min (y : ℝ≥0) (N : ℕ) :
    ∑ l ∈ Finset.range N, ((min 1 (y - (l : ℝ≥0)) : ℝ≥0) : ℝ) = min (y : ℝ) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, NNReal.coe_min, NNReal.coe_sub_def]
    have hy := y.2
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

private theorem sum_thresholds_eq_min_floor (y : ℝ≥0) (N : ℕ) :
    ∑ l ∈ Finset.range N, (((if (l : ℝ≥0) + 1 ≤ y then 1 else 0 : ℝ≥0)) : ℝ) = ((min ⌊y⌋₊ N : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : (N : ℝ≥0) + 1 ≤ y
    · have hN : N + 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff bot_le).2 (by exact_mod_cast h)
      simp only [h, ↓reduceIte]
      rw [min_eq_right (by omega), min_eq_right hN]
      push_cast; ring
    · have hN : ⌊y⌋₊ < N + 1 := by
        rw [Nat.floor_lt bot_le]; push_cast; exact not_le.1 h
      simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]
      simp

private theorem sum_dyadicLayers_eq_scaled (h₀ : ℕ) (P : σ → WeightSystem) (α : σ) (j : ℕ) (k : ℤ) (hP : P α j k ≤ 1) :
    ∑ l : Fin (2 ^ h₀), (dyadicLayers h₀ P (α, l) j k : ℝ) = 2 ^ h₀ * (P α j k : ℝ) := by
  have e := Fin.sum_univ_eq_sum_range
    (fun l => ((min 1 ((2 : ℝ≥0) ^ h₀ * P α j k - (l : ℝ≥0)) : ℝ≥0) : ℝ)) (2 ^ h₀)
  simp only [dyadicLayers]
  rw [e, sum_capped_sub_eq_min, min_eq_left]
  · push_cast; ring
  · have h1 : (P α j k : ℝ) ≤ 1 := by exact_mod_cast hP
    push_cast
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) h₀]

private theorem sum_layer_rounding_loss_le_one (h₀ : ℕ) (P : σ → WeightSystem) (α : σ) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (2 ^ h₀), ((dyadicLayers h₀ P (α, l) j k : ℝ) - binaryDyadicLayers h₀ P (α, l) j k) ≤ 1 := by
  have e1 := Fin.sum_univ_eq_sum_range
    (fun l => ((min 1 ((2 : ℝ≥0) ^ h₀ * P α j k - (l : ℝ≥0)) : ℝ≥0) : ℝ)) (2 ^ h₀)
  have e2 := Fin.sum_univ_eq_sum_range
    (fun l => (((if (l : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P α j k then 1 else 0 : ℝ≥0)) : ℝ)) (2 ^ h₀)
  rw [Finset.sum_sub_distrib]
  simp only [dyadicLayers, binaryDyadicLayers]
  rw [e1, e2, sum_capped_sub_eq_min, sum_thresholds_eq_min_floor]
  set y : ℝ≥0 := (2 : ℝ≥0) ^ h₀ * P α j k
  have hy : (y : ℝ) < ⌊y⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one y
  push_cast
  simp only [min_def]
  split_ifs <;> linarith

private theorem sum_weight_eq_sum_mul_exp_sub (h₀ : ℕ) (Q : σ × Fin (2 ^ h₀) → WeightSystem) (α : σ) (η : ℝ) :
    ∑ l : Fin (2 ^ h₀), WeightSystem.wt (Q (α, l)) η m k₀ k₁ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
      (∑ l : Fin (2 ^ h₀), (Q (α, l) j k : ℝ)) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  simp only [WeightSystem.wt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

private theorem sum_exp_sub_Ico (η : ℝ) (hk : k₀ ≤ k₁) :
    ∑ k ∈ Finset.Ico k₀ k₁, (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
      Real.exp (k₁ * η) - Real.exp (k₀ * η) := by
  induction k₁, hk using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [show Finset.Ico k₀ (n + 1) = insert n (Finset.Ico k₀ n) by ext; simp; omega,
      Finset.sum_insert (by simp), ih]
    push_cast
    ring

theorem sum_dyadicLayers_wt_eq (h₀ : ℕ) {P : σ → WeightSystem} (hP : ∀ α j k, P α j k ≤ 1) (η : ℝ) (α : σ) :
    ∑ l : Fin (2 ^ h₀), WeightSystem.wt (dyadicLayers h₀ P (α, l)) η m k₀ k₁ = 2 ^ h₀ * WeightSystem.wt (P α) η m k₀ k₁ := by
  rw [sum_weight_eq_sum_mul_exp_sub h₀ (dyadicLayers h₀ P) α η]
  simp only [WeightSystem.wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [sum_dyadicLayers_eq_scaled h₀ P α j k (hP α j k)]
  ring

theorem dyadic_weight_rounding_loss_le (h₀ : ℕ) {P : σ → WeightSystem} (hP : ∀ α, (P α).withinBounds m k₀ k₁) {η : ℝ} (hη : 0 ≤ η)
    (hk : k₀ ≤ k₁) (α : σ) :
    ∑ l : Fin (2 ^ h₀), WeightSystem.wt (dyadicLayers h₀ P (α, l)) η m k₀ k₁ -
        ∑ l : Fin (2 ^ h₀), WeightSystem.wt (binaryDyadicLayers h₀ P (α, l)) η m k₀ k₁ ≤
      m * (Real.exp (k₁ * η) - Real.exp (k₀ * η)) := by
  rw [sum_weight_eq_sum_mul_exp_sub h₀ (dyadicLayers h₀ P) α η, sum_weight_eq_sum_mul_exp_sub h₀ (binaryDyadicLayers h₀ P) α η, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← sub_mul, ← Finset.sum_sub_distrib]
        refine mul_le_of_le_one_left (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (sum_layer_rounding_loss_le_one h₀ P α j k)
        nlinarith
    _ = m * (Real.exp (k₁ * η) - Real.exp (k₀ * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_exp_sub_Ico η hk]

private theorem measurable_coe_to_bounded_step2 (Q : WeightSystem) (h η : ℝ) (j : ℕ) :
    Measurable fun μ => ((Q.toBoundedStep h η j μ : ℝ≥0) : ℝ) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.coe_nnreal_real (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  exact (measurable_from_top (f := fun z : ℤ => Q j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem coe_to_bounded_step_le_one {Q : WeightSystem} (hQ : ∀ j k, Q j k ≤ 1) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (Q.toBoundedStep h η j μ : ℝ) ≤ 1 := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact_mod_cast hQ _ _
  · simp

private theorem toBoundedStep_eq_zero_of_row_zero {Q : WeightSystem} {j : ℕ} (hQ : ∀ k, Q j k = 0) (h η μ : ℝ) : Q.toBoundedStep h η j μ = 0 := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact hQ _
  · rfl

private theorem mem_Ioc_of_toBoundedStep_ne_zero {Q : WeightSystem} (hs : ∀ j k, Q j k ≠ 0 → k₀ ≤ k ∧ k < k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) {j : ℕ} {μ : ℝ} (hNonzero : Q.toBoundedStep h η j μ ≠ 0) :
    μ ∈ Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η)) := by
  unfold WeightSystem.toBoundedStep at hNonzero
  by_cases hμ : 0 < μ
  swap
  · simp only [hμ, ↓reduceIte] at hNonzero
    exact absurd rfl hNonzero
  simp only [hμ, ↓reduceIte] at hNonzero
  obtain ⟨h1, h2⟩ := hs _ _ hNonzero
  have hRatioPos : 0 < μ / h := div_pos hμ hh
  have hKZeroLt : (k₀ : ℝ) < Real.log (μ / h) / η := Int.lt_ceil.1 (by omega)
  have hLogLeK : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 (by omega)
  rw [lt_div_iff₀ hη] at hKZeroLt
  rw [div_le_iff₀ hη] at hLogLeK
  have e1 := Real.exp_lt_exp.2 hKZeroLt
  have e2 := Real.exp_le_exp.2 hLogLeK
  rw [Real.exp_log hRatioPos, lt_div_iff₀ hh] at e1
  rw [Real.exp_log hRatioPos, div_le_iff₀ hh] at e2
  exact ⟨by rw [mul_comm]; exact e1, by rw [mul_comm]; exact e2⟩

private theorem integrable_indicator_Ioc_inv {c d : ℝ} (hc : 0 < c) :
    Integrable (Set.indicator (Set.Ioc c d) fun μ : ℝ => μ⁻¹) := by
  have hg : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc c d) :=
    ((continuousOn_inv₀.mono fun x hx => Set.mem_compl_singleton_iff.2
      (ne_of_gt (hc.trans_le hx.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  exact (integrable_indicator_iff measurableSet_Ioc).2 hg

private theorem integrable_on_Ioi_of_le_indicator_inv {F : ℝ → ℝ} {c d : ℝ} (hc : 0 < c) (hF : Measurable F)
    (hb : ∀ μ, 0 < μ → |F μ| ≤ Set.indicator (Set.Ioc c d) (fun μ => μ⁻¹) μ) :
    IntegrableOn F (Set.Ioi 0) := by
  refine Integrable.mono' (integrable_indicator_Ioc_inv (d := d) hc).integrableOn hF.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun μ hμ => by simpa [Real.norm_eq_abs] using hb μ hμ)

private theorem integral_Ioi_indicator_inv_eq_log_div {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    ∫ μ in Set.Ioi 0, Set.indicator (Set.Ioc c d) (fun μ : ℝ => μ⁻¹) μ = Real.log (d / c) := by
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (show Set.Ioc c d ⊆ Set.Ioi 0 from fun x hx => hc.trans hx.1),
    ← intervalIntegral.integral_of_le hcd, integral_inv_of_pos hc (hc.trans_le hcd)]

private theorem energy_gap_eq_sum_integral_sq_sub {n : ℕ} {a b : ℕ → ℝ → ℝ≥0}
    (haEq2 : ∀ j, IntegrableOn (fun μ => (a j μ : ℝ) * a j μ / μ) (Set.Ioi 0))
    (hImageEq9 : ∀ j, IntegrableOn (fun μ => (b j μ : ℝ) * b j μ / μ) (Set.Ioi 0))
    (hab : ∀ j, IntegrableOn (fun μ => (a j μ : ℝ) * b j μ / μ) (Set.Ioi 0)) :
    PrimePowerApproximation.energyDistanceSq2 n a b = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi 0, ((a j μ : ℝ) - b j μ) ^ 2 / μ := by
  unfold PrimePowerApproximation.energyDistanceSq2 ZeroEstimates.crossEnergy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (haEq2 j) (hImageEq9 j), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (haEq2 j).add (hImageEq9 j)
  · exact (hab j).const_mul 2

private theorem abs_step_div_le_indicator_inv {Q Q' : WeightSystem} (hQ : Q.withinBounds m k₀ k₁) (hQ' : Q'.withinBounds m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (j : ℕ) {μ : ℝ} (hμ : 0 < μ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |F s t| ≤ 1) (hF0 : F 0 0 = 0) :
    |F (Q.toBoundedStep h η j μ) (Q'.toBoundedStep h η j μ) / μ| ≤
      Set.indicator (Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η))) (fun μ => μ⁻¹) μ := by
  by_cases hm : μ ∈ Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η))
  · rw [Set.indicator_of_mem hm, abs_div, abs_of_pos hμ, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hμ.le) (hF _ _ (NNReal.coe_nonneg _)
      (coe_to_bounded_step_le_one hQ.2.1 h η j μ) (NNReal.coe_nonneg _) (coe_to_bounded_step_le_one hQ'.2.1 h η j μ))
  · have h1 : Q.toBoundedStep h η j μ = 0 := by_contra fun hNonzero => hm (mem_Ioc_of_toBoundedStep_ne_zero hQ.2.2.2 hh hη hNonzero)
    have h2 : Q'.toBoundedStep h η j μ = 0 := by_contra fun hNonzero => hm (mem_Ioc_of_toBoundedStep_ne_zero hQ'.2.2.2 hh hη hNonzero)
    rw [Set.indicator_of_notMem hm, h1, h2]
    simp [hF0]

theorem sum_dyadic_rounding_energy_le (n h₀ : ℕ) {P : σ → WeightSystem} (hP : ∀ α, (P α).withinBounds m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (hk : k₀ ≤ k₁) (α : σ) :
    ∑ l : Fin (2 ^ h₀), PrimePowerApproximation.energyDistanceSq2 n (boundedStepFamily h η (dyadicLayers h₀ P) (α, l)) (boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l)) ≤
      m * ((k₁ - k₀ : ℤ) * η) := by
  have hc : 0 < h * Real.exp (k₀ * η) := mul_pos hh (Real.exp_pos _)
  have hcd : h * Real.exp (k₀ * η) ≤ h * Real.exp (k₁ * η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le))
      hh.le
  have hS := fun l : Fin (2 ^ h₀) => dyadicLayers_withinBounds h₀ hP (α, l)
  have hR := fun l : Fin (2 ^ h₀) => binaryDyadicLayers_withinBounds h₀ hP (α, l)
  have hint : ∀ Q Q' : WeightSystem, Q.withinBounds m k₀ k₁ → Q'.withinBounds m k₀ k₁ → ∀ j,
      IntegrableOn (fun μ => (Q.toBoundedStep h η j μ : ℝ) * Q'.toBoundedStep h η j μ / μ) (Set.Ioi 0) :=
    fun Q Q' hQ hQ' j => integrable_on_Ioi_of_le_indicator_inv hc
      (((measurable_coe_to_bounded_step2 Q h η j).mul (measurable_coe_to_bounded_step2 Q' h η j)).div measurable_id)
      fun μ hμ => abs_step_div_le_indicator_inv hQ hQ' hh hη j hμ (fun s t => s * t)
        (fun s t hs hs1 ht hKZeroLt => by rw [abs_of_nonneg (mul_nonneg hs ht)]; nlinarith) (by simp)
  have hsq : ∀ Q Q' : WeightSystem, Q.withinBounds m k₀ k₁ → Q'.withinBounds m k₀ k₁ → ∀ j,
      IntegrableOn (fun μ => ((Q.toBoundedStep h η j μ : ℝ) - Q'.toBoundedStep h η j μ) ^ 2 / μ) (Set.Ioi 0) :=
    fun Q Q' hQ hQ' j => integrable_on_Ioi_of_le_indicator_inv hc
      ((((measurable_coe_to_bounded_step2 Q h η j).sub (measurable_coe_to_bounded_step2 Q' h η j)).pow_const 2).div measurable_id)
      fun μ hμ => abs_step_div_le_indicator_inv hQ hQ' hh hη j hμ (fun s t => (s - t) ^ 2)
        (fun s t hs hs1 ht hKZeroLt => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) (by simp)
  have hL : Real.log (h * Real.exp (k₁ * η) / (h * Real.exp (k₀ * η))) = ((k₁ - k₀ : ℤ) : ℝ) * η := by
    rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    ring
  calc ∑ l : Fin (2 ^ h₀), PrimePowerApproximation.energyDistanceSq2 n (boundedStepFamily h η (dyadicLayers h₀ P) (α, l)) (boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l))
      = ∑ l : Fin (2 ^ h₀), ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi 0,
          ((boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ : ℝ) - boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun l _ => energy_gap_eq_sum_integral_sq_sub
          (hint (dyadicLayers h₀ P (α, l)) (dyadicLayers h₀ P (α, l)) (hS l) (hS l))
          (hint (binaryDyadicLayers h₀ P (α, l)) (binaryDyadicLayers h₀ P (α, l)) (hR l) (hR l))
          (hint (dyadicLayers h₀ P (α, l)) (binaryDyadicLayers h₀ P (α, l)) (hS l) (hR l))
    _ = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi 0, ∑ l : Fin (2 ^ h₀),
          ((boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ : ℝ) - boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ) ^ 2 / μ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum]
        exact fun l _ => hsq (dyadicLayers h₀ P (α, l)) (binaryDyadicLayers h₀ P (α, l)) (hS l) (hR l) j
    _ ≤ ∑ j ∈ Finset.range n, (if j < m then ((k₁ - k₀ : ℤ) : ℝ) * η else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hj
        · rw [← hL, ← integral_Ioi_indicator_inv_eq_log_div hc hcd]
          refine setIntegral_mono_on (integrable_finsetSum _ fun l _ =>
            hsq (dyadicLayers h₀ P (α, l)) (binaryDyadicLayers h₀ P (α, l)) (hS l) (hR l) j)
            (integrable_indicator_Ioc_inv hc).integrableOn measurableSet_Ioi fun μ hμ => ?_
          have hμ' : 0 < μ := hμ
          by_cases hm : μ ∈ Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η))
          · rw [Set.indicator_of_mem hm, ← Finset.sum_div, div_eq_mul_inv]
            refine mul_le_of_le_one_left (inv_nonneg.2 hμ'.le) ?_
            set logStep : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hkMu
            have ev : ∀ Q : WeightSystem, Q.toBoundedStep h η j μ = Q j logStep := fun Q => by
              simp only [WeightSystem.toBoundedStep, hμ', ↓reduceIte, logStep]
            calc ∑ l : Fin (2 ^ h₀),
                  ((boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ : ℝ) - boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ) ^ 2
                ≤ ∑ l : Fin (2 ^ h₀), ((dyadicLayers h₀ P (α, l) j logStep : ℝ) - binaryDyadicLayers h₀ P (α, l) j logStep) := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  have e1 : boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ = dyadicLayers h₀ P (α, l) j logStep := ev _
                  have e2 : boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ = binaryDyadicLayers h₀ P (α, l) j logStep := ev _
                  rw [e1, e2]
                  have h0 : (binaryDyadicLayers h₀ P (α, l) j logStep : ℝ) ≤ dyadicLayers h₀ P (α, l) j logStep := by
                    exact_mod_cast binaryDyadicLayers_le_dyadicLayers h₀ P (α, l) j logStep
                  have h1 : (dyadicLayers h₀ P (α, l) j logStep : ℝ) ≤ 1 := by exact_mod_cast (hS l).2.1 j logStep
                  nlinarith [NNReal.coe_nonneg (binaryDyadicLayers h₀ P (α, l) j logStep)]
              _ ≤ 1 := sum_layer_rounding_loss_le_one h₀ P α j _
          · rw [Set.indicator_of_notMem hm]
            refine le_of_eq (Finset.sum_eq_zero fun l _ => ?_)
            have e1 : boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ = 0 :=
              by_contra fun hNonzero => hm (mem_Ioc_of_toBoundedStep_ne_zero (hS l).2.2.2 hh hη hNonzero)
            have e2 : boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ = 0 :=
              by_contra fun hNonzero => hm (mem_Ioc_of_toBoundedStep_ne_zero (hR l).2.2.2 hh hη hNonzero)
            rw [e1, e2]
            simp
        · have hz : ∀ μ : ℝ, (∑ l : Fin (2 ^ h₀),
              ((boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ : ℝ) - boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ) ^ 2 / μ) = 0 :=
            fun μ => Finset.sum_eq_zero fun l _ => by
              have e1 : boundedStepFamily h η (dyadicLayers h₀ P) (α, l) j μ = 0 :=
                toBoundedStep_eq_zero_of_row_zero (fun k => (hS l).2.2.1 j k (not_lt.1 hj)) h η μ
              have e2 : boundedStepFamily h η (binaryDyadicLayers h₀ P) (α, l) j μ = 0 :=
                toBoundedStep_eq_zero_of_row_zero (fun k => (hR l).2.2.1 j k (not_lt.1 hj)) h η μ
              rw [e1, e2]
              simp
          simp only [hz, integral_zero, le_refl]
    _ ≤ m * (((k₁ - k₀ : ℤ) : ℝ) * η) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by exact_mod_cast sub_nonneg.2 hk) hη.le)
        exact_mod_cast (Finset.card_le_card fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          exact hj.2).trans (Finset.card_range m).le

end ZetaTheory.SieveParams.IntegralDifferentialLift
