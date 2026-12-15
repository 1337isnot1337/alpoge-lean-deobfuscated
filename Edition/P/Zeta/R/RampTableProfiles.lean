/- Reading edition
Proves bounds for a clipped ramp slope, its Lipschitz behaviour and monotonicity, then
shows ramp tables built from decreasing profiles remain decreasing, giving profile
properties under harmonic balance.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.L.LiftedStepFamilyWeights
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.H.HighWeightTableBounds
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.S.SteppedProfileWithinBounds
public import P.Zeta.W.WeightProfileSupportBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.LayerDecomposition

section Estimates25

variable {r : ℕ}

private theorem rampSlope_nonneg (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ scaledTentWeight a b j μ := le_max_left _ _

private theorem rampSlope_le {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : scaledTentWeight a b j μ ≤ 3 * a * b j μ := by
  unfold scaledTentWeight
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem clipped_ramp_lipschitz {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have hMinExprDiffBound : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, hDistConeLe⟩ | ⟨h1, hDistConeLe⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := hMinExprDiffBound

private theorem ramp_combo_mono {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + scaledTentWeight a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + scaledTentWeight a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := clipped_ramp_lipschitz ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (scaledTentWeight a b j' μ - scaledTentWeight a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(scaledTentWeight a b j' μ - scaledTentWeight a b j μ) * ρ| := le_abs_self _
      _ = |scaledTentWeight a b j' μ - scaledTentWeight a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

private theorem abs_rho_le_half (i : Fin (r + 1)) : |ProjectiveLineShells.rho2 r i| ≤ r / 2 := by
  unfold ProjectiveLineShells.rho2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end Estimates25

private theorem is_decreasing_profile_mono6 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile m b) (hmn : m ≤ n) :
    ZeroEstimates.IsDecreasingProfile n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem rampTable_decreasing {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (hStepBound12 : ZeroEstimates.IsDecreasingProfile n b)
    (hHeightLe32 : ZeroEstimates.IsDecreasingProfile n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    IsDecreasingTable n (highWeightTable r a b c) := by
  obtain ⟨bSeq, ⟨hBFirst, hBSecond⟩, hba, hbz⟩ := hStepBound12
  obtain ⟨cSeq, ⟨hCFirst, hBc⟩, hca, hcz⟩ := hHeightLe32
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (hCFirst + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := bSeq m
    have hc := cSeq m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold scaledTentWeight
    fun_prop
  · simp only [highWeightTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ hCFirst := by exact_mod_cast hBc m μ
      have hBLeOne : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have hNonneg6 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := rampSlope_nonneg a b m μ
      have hg := rampSlope_le ha b m μ
      have hρ := (abs_le.mp (abs_rho_le_half (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : scaledTentWeight a b m μ * ProjectiveLineShells.rho2 r i ≤ scaledTentWeight a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : scaledTentWeight a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * hCFirst := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left hBLeOne (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [highWeightTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hBCStep : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have hNonneg6 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := ramp_combo_mono (r := r) ha b (hba m μ) (abs_rho_le_half i)
      nlinarith
    · exact le_refl _
  · funext μ
    have hNonneg6 : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : scaledTentWeight a b m μ = 0 := by
      unfold scaledTentWeight
      rw [hNonneg6]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [highWeightTable, Set.indicator, Pi.zero_apply]
    rw [hg, hNonneg6, hc0]
    simp

theorem exists_rampTable_properties : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {stepFamily : Φ × Fin (r + 1) → WeightSystem},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    (∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)) →
    (∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) → (∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) →
    (∀ x : GridParameters Φ β r, ZeroEstimates.IsDecreasingProfile sc.n (StepFamilyLift.scaledStepFamily2 h η β r stepFamily x)) ∧
    (∀ α, IsDecreasingTable sc.n (highWeightTable (segmentDegree β r) (scaledHeight2 h) ((stepFamily α).toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η))) ∧
    (∀ α, IsDecreasingTable sc.n (fun l : Fin (segmentDegree β r + 1) => (liftedStepFamily (β := β) h η stepFamily (α, l)).toBoundedStep h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc stepFamily hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have hStepFamilyWithinBounds : ∀ α, (stepFamily α).withinBounds r k₀ (logTwoIndex η) := fun α =>
    withinBounds_of_stepped_le_excess hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact HighWeightBounds.isDecreasingProfile_smul3 (WeightSystem.toBoundedStep_isBounded (hStepFamilyWithinBounds x.1) h η) hrn _
  · have hc : WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η = (r : ℝ≥0) • (stepFamily α).toBoundedStep h η := by
      funext j μ
      simp only [WeightSystem.toBoundedStep, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine rampTable_decreasing (by unfold scaledHeight2; linarith [hN.h_pos])
      (is_decreasing_profile_mono6 (WeightSystem.toBoundedStep_isBounded (hStepFamilyWithinBounds α) h η) hrn)
      (HighWeightBounds.isDecreasingProfile_smul3 (WeightSystem.toBoundedStep_isBounded (hStepFamilyWithinBounds α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [WeightSystem.toBoundedStep]
      split_ifs
      · exact (hStepFamilyWithinBounds α).2.1 _ _
      · exact zero_le_one
    · simp only [WeightSystem.toBoundedStep, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact is_decreasing_profile_mono6 (WeightSystem.toBoundedStep_isBounded (withinBounds_liftedProfile hN (hStepFamilyWithinBounds α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end ZetaTheory.SieveParams.RampTable
