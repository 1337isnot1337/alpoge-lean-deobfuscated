/- Reading edition
Combines a first-layer integral estimate with parameter bounds to control the total
squared logarithmic distance between capped tower profiles and truncated difference
profiles.
-/

module
public import P.AuxiliaryBounds.T.TileGapEnergyLogBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates

open ZeroEstimates.RectangleRepresentation

section
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

theorem left_leaf_mem_unit_interval (A α : ℕ) (x : ℝ) : 0 ≤ clippedAffineRamp A α x ∧ clippedAffineRamp A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem left_leaf_zero (A α : ℕ) : clippedAffineRamp A α 0 = 0 := by
  unfold clippedAffineRamp
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem scaled_level_pos (g : ExtendedGridPoint) (L : ℕ) : 0 < g.scaledLevel2 L := by
  unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
  exact mul_pos g.beta_pos (Real.exp_pos _)

theorem tile_gap_energy_zero_le_integral (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) :
    tileGapEnergy hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.scaledLevel2 L),
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := scaled_level_pos g L
  set Q : ℝ → ℝ := fun μ => (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a 0 μ : ℝ) -
      ((tilingTower hT α a α.isLt).truncatedDifferenceProfile (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have hOneLeMSq : 2 ≤ m := by
    have h6 := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) h6
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.hBaseBound9
  have hwdPos : 0 < wd := hT.hWdPos2
  have hIntEqIoi : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.scaledLevel2 L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.scaledLevel2 L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases hNotLt4 : g.scaledLevel2 L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hNotLt4)]
      · rw [Set.indicator_of_notMem (fun h' => hNotLt4 (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [cappedTowerProfile_eq_of_le_level hR hT hE α a 0 hμ (not_lt.1 hNotLt4)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have hQZeroOfGtR : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, innerWindow_eq_zero_of_large hOneLeMSq hℓ hwdPos h1, left_leaf_zero, if_neg h2]
    simp
  have hQMeasurable : Measurable Q := by
    have hφ := measurable_innerWindow g L m ℓ wd
    have hCompMeasurable : Measurable fun μ => clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd μ) := by
      unfold clippedAffineRamp
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((hCompMeasurable.sub hind).pow_const 2).div measurable_id
  have hQIntegrableOn : IntegrableOn Q (Set.Ioi (g.scaledLevel2 L)) := by
    have hCutoffLeR : g.scaledLevel2 L ≤ R := by
      have e1 : g.scaledLevel2 L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.hLowerLe
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.scaledLevel2 L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hCutoffLeR]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.scaledLevel2 L)⁻¹) ?_ hQMeasurable.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := left_leaf_mem_unit_interval (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd μ)
        have hsq : (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have hQNonneg : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg hQNonneg]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.scaledLevel2 L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (hQZeroOfGtR μ hμ).symm) measurableSet_Ioi
  rw [show tileGapEnergy hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, hIntEqIoi]
  refine integral_mono_of_nonneg ?_ hQIntegrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (cappedTowerProfile_sq_err_zero_le hR hT hE α a hμ) hμ0.le

theorem tile_energy_error_terms_le (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.scaledLevel2 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.hAOne8
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.hCastBound3
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.etaLe2
  have hEtaPos : 0 < g.η := g.eta_pos
  have hX : Real.log ((m : ℝ) * wd / g.scaledLevel2 L) ≤ (m : ℝ) / 24 := hR.log_width_le
  have hTwoLeMPow : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have hMPowRatioLeOne : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hTwoLeMPow (by positivity)
  have hOneLeMSq : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.scaledLevel2 L) = X at *
  have hAPos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hAEtaLeOne : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη hEtaPos.le (by positivity)) hMPowRatioLeOne
  have hAEtaNonneg : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have hBoundLeMSqHalf : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hBoundLeMSqHalf hAPos.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ hAPos.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem sum_capped_tower_gap_energy_le (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a d μ : ℝ) -
            ((tilingTower hT α a α.isLt).truncatedDifferenceProfile (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), tileGapEnergy hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have h6 := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) h6
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), tileGapEnergy hT ℓ α a d =
      tileGapEnergy hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), tileGapEnergy hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), tileGapEnergy hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have hEProp := hE.2.2.2.1
    push_cast at hEProp
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), tileGapEnergy hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.scaledLevel2 L),
            (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => tile_gap_energy_zero_le_integral hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.scaledLevel2 L),
            (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.scaledLevel2 L),
            (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left hEProp (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), tileGapEnergy hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.scaledLevel2 L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.scaledLevel2 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => sum_tileGapEnergy_le hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (tile_energy_error_terms_le hR)

end

end ZeroEstimates
