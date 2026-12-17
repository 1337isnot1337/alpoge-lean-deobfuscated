/- Reading edition
Proves `clampedRound_sq_eq_sum`: if `0 < κ`, `1 ≤ b`, and `b ∣ 2 * radius8`, then `clampedRound
κ b radius8 θ x ^ 2` equals a sum over `sampledJetOrders radius8 b` of weighted indicators of
sets `Set.Ici (κ * ((i : ℝ) - radius8 - θ))`. Proves `normFromZero_clampedStage_sq`: under the
same conditions on `κ`, `b`, and `radius8`, and with `g.det ≠ 0`, `norm2 (clampedJetFiltration c
g hg hκ b radius8 θ q) ^ 2 = q * weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ)`.
Proves `dist_stage_zero_le_sqrt_mul`: with the further stated hypotheses `M.mass2 = 1`, `0 ≤ θ`,
and `θ < b`, there is a sequence `ε` tending to `0` such that `dist (clampedCombinedStage c g hg
hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q) ≤ √(q : ℝ) * (√(weightedGrowthSum radius8 b
(scaledStepFamily c κ radius8 θ)) + ε q)` for `1 ≤ q`. The proof takes `ε` to be constantly `0`
and does not use the mass or `θ`-range hypotheses. Warning: `CoordinatePair` is a natural-number
quotient, `hNormEstimate` states only `θ < b`, and `hUpper13` is a defining equation.
-/

module

public import P.Zeta.C.ClampedRoundingStageDefinitions
public import P.Zeta.S.ScaledFamilyDefectBoundTruncated
import P.Auxiliary.J.JointMeasureMarginalsAndMoments
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiltrationCompositionAndJointMeasures
import P.Auxiliary.F.FiltrationJointMeasureMoments
import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.ClampedStage

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem clampedRound_sq_eq_sum {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) (θ x : ℝ) :
    clampedRound κ b radius8 θ x ^ 2 = ∑ i ∈ sampledJetOrders radius8 b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - radius8 - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨CoordinatePair, hK⟩ := hBDvd
  have hbRealPos : (0 : ℝ) < b := by exact_mod_cast hb
  have hTwiceRDivBEqCount : 2 * radius8 / b = CoordinatePair := by rw [hK]; exact Nat.mul_div_cancel_left CoordinatePair (by omega)
  have hCountMulBEqTwiceR : (CoordinatePair : ℝ) * b = 2 * (radius8 : ℝ) := by
    have : ((2 * radius8 : ℕ) : ℝ) = ((b * CoordinatePair : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * radius8 / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold sampledJetOrders
  have hIccEqIco : Finset.Icc 1 CoordinatePair = Finset.Ico 1 (CoordinatePair + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, hTwiceRDivBEqCount, hIccEqIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + radius8 + θ with hy
  set m : ℝ := min (max y 0) (2 * (radius8 : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have hmLeTwiceR : m ≤ 2 * (radius8 : ℝ) := min_le_right _ _
  have hkNonneg : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 hbRealPos.le)
  have hkLeCount : k ≤ CoordinatePair := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ CoordinatePair := by rw [div_le_iff₀ hbRealPos]; linarith
    push_cast; linarith
  have hValueEqBMulK : clampedRound κ b radius8 θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range CoordinatePair, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - radius8 - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have htLtCount : t < CoordinatePair := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (radius8 : ℝ) := by
      rw [← hCountMulBEqTwiceR]
      have : ((1 + t : ℕ) : ℝ) ≤ CoordinatePair := by exact_mod_cast (by omega : 1 + t ≤ CoordinatePair)
      exact mul_le_mul_of_nonneg_right this hbRealPos.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - radius8 - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - radius8 - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - radius8 - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - radius8 - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ hbRealPos]
        push_cast
        constructor <;> intro h <;> linarith
      have hStepLeMIffLeY : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, hStepLeMIffLeY]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set kNat : ℕ := k.toNat with hUpper13
  have hkNatCast : (kNat : ℤ) = k := Int.toNat_of_nonneg hkNonneg
  have hkNatLeCount : kNat ≤ CoordinatePair := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hkNatLeCount]
  have h1 : ∑ t ∈ Finset.range kNat, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range kNat, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico kNat CoordinatePair, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) kNat, hValueEqBMulK]
  have : ((kNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkNatCast
  rw [this]
  push_cast
  ring

theorem normFromZero_clampedStage_sq (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) (θ : ℝ) (q : ℕ) :
    norm2 (clampedJetFiltration c g hg hκ b radius8 θ q) ^ 2 = q * weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ) := by
  set x : Filtration2 (M.Sub (Fin q)) := c.jets g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (Filtration2.jointMeasure x x) := (Filtration2.exists_joint_measure x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.extendedGroupLaw := by unfold Filtration2.extendedGroupLaw; infer_instance
  have hmeas : Measurable (clampedRound κ b radius8 θ) := (clampedRound_isReparam hκ b radius8 θ).1.measurable
  rw [Filtration2.norm_sq_eq_integral_sq, clampedJetFiltration, Filtration2.FiltrationCalculus.distribution_comp,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  simp_rw [clampedRound_sq_eq_sum hκ hb hBDvd θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold weightedGrowthSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    Filtration2.distribution_Ici, smul_eq_mul, mul_one, FiniteRankModel.val_eq_dim]
  have hStepEqComponent : x.step (κ * ((i : ℝ) - radius8 - θ)) = (c.step (κ * ((i : ℝ) - radius8 - θ))).jets g q :=
    IsFiltration.toFiltration_step _ _
  rw [hStepEqComponent, LocalModels.SaturatedFamily.val_jet _ hg]
  simp only [scaledStepFamily]
  ring

theorem dist_stage_zero_le_sqrt_mul (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (clampedCombinedStage c g hg hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q) ≤
        √(q : ℝ) * (√(weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ)) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (clampedCombinedStage c g hg hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q) = norm2 (clampedJetFiltration c g hg hκ b radius8 θ q) := by
    rw [dist_comm]
    exact dist_self_box _ _
  rw [hd]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (normFromZero_clampedStage_sq c hg hκ hb hBDvd θ q).le)

end ZetaTheory.Probabilistic.ClampedStage
