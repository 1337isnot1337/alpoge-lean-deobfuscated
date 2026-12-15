/- Reading edition
Bounds the scaled block minimum Gram self-pairing of a profile transfer amount by the
depth times the squared upper support endpoint and the natural logarithm of two.
-/

module
public import P.Zeta.F.FibreInterpGramLowerBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsAdmissibleZeta.TransferAmountGramBound
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sq_mul_blockMinGram_transferAmount_le {a c : ℕ → ℝ → ℝ≥0} (hca : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ) {lo hi : ℝ≥0} (hlo : 1 ≤ lo)
    (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * blockMinGram p n (transferAmount k a c) (transferAmount k a c) ≤ n * hi ^ 2 * Real.log 2 := by
  haveI : IsFiniteMeasure (logMeasure p) := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure2
  have hKPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hLoPos : (0 : ℝ) < lo := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hlo)
  have hLoGeOne : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hm : logMeasure p (Set.Icc (lo : ℝ) hi) ≤ ENNReal.ofReal (Real.log 2) := by
    unfold logMeasure
    rw [withDensity_apply _ measurableSet_Icc]
    have hint : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Icc (lo : ℝ) hi) :=
      (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (lo : ℝ) hi) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc
    calc ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ ∂volume.restrict (Set.Ico (1 : ℝ) p)
        ≤ ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ :=
          lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
      _ = ENNReal.ofReal (∫ μ in Set.Icc (lo : ℝ) hi, μ⁻¹) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact inv_nonneg.2 (by linarith [hμ.1])
      _ ≤ ENNReal.ofReal (Real.log 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_or_gt (lo : ℝ) hi with hle | hlt
          · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
              integral_inv_of_pos hLoPos (by linarith)]
            refine Real.log_le_log (div_pos (by linarith) hLoPos) ?_
            rw [div_le_iff₀ hLoPos]
            linarith
          · rw [Set.Icc_eq_empty (not_le.2 hlt), Measure.restrict_empty, integral_zero_measure]
            exact Real.log_nonneg (by norm_num)
  have hMeasureLe : (logMeasure p).real (Set.Icc (lo : ℝ) hi) ≤ Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num)) hm
  unfold blockMinGram
  rw [Finset.mul_sum]
  have hn : (n : ℝ) * hi ^ 2 * Real.log 2 = ∑ _i ∈ Finset.range n, ((hi : ℝ) ^ 2 * Real.log 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hn]
  refine Finset.sum_le_sum fun i _ => ?_
  set t := transferAmount k a c i with ht
  have hWeightSqLe : ∀ μ, (k : ℝ) ^ 2 * ((cut2 p t μ : ℝ) * (cut2 p t μ : ℝ)) ≤
      (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ := by
    intro μ
    have hIndicatorNonneg : 0 ≤ (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) μ
    by_cases hWindowMeas2 : μ ∈ admissibleWindow p
    · have hμ := ZeroEstimates.Cone.Weight3.pos_of_mem_admissible_window hWindowMeas2
      have hCut3 : cut2 p t μ = t μ := Set.indicator_of_mem hWindowMeas2 _
      rw [hCut3]
      by_cases hac : a i μ = c i μ
      · have h0 : t μ = 0 := by simp only [ht, transferAmount, hac, if_true]
        simp [h0, hIndicatorNonneg]
      · have h1 : (t μ : ℝ) = μ / k := by
          simp only [ht, transferAmount, hac, if_false, NNReal.coe_div, NNReal.coe_natCast,
            Real.coe_toNNReal μ hμ.le]
        have ha0 : a i μ ≠ 0 := by
          intro h0
          have := hca i μ hWindowMeas2
          rw [h0, nonpos_iff_eq_zero] at this
          exact hac (h0.trans this.symm)
        obtain ⟨hl, hh⟩ := hsupp i μ ha0
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from ⟨hl, hh⟩), h1]
        have : (k : ℝ) ^ 2 * (μ / k * (μ / k)) = μ ^ 2 := by field_simp
        rw [this]
        exact pow_le_pow_left₀ hμ.le hh 2
    · have hCut3 : cut2 p t μ = 0 := Set.indicator_of_notMem hWindowMeas2 _
      simp [hCut3, hIndicatorNonneg]
  unfold logInner
  rw [← integral_const_mul]
  calc ∫ μ, (k : ℝ) ^ 2 * ((cut2 p t μ : ℝ) * (cut2 p t μ : ℝ)) ∂logMeasure p
      ≤ ∫ μ, (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          ((integrable_const _).indicator measurableSet_Icc) (Filter.Eventually.of_forall hWeightSqLe)
    _ = (logMeasure p).real (Set.Icc (lo : ℝ) hi) * (hi : ℝ) ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ (hi : ℝ) ^ 2 * Real.log 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hMeasureLe (sq_nonneg _)

end ZetaTheory.IsAdmissibleZeta.TransferAmountGramBound
