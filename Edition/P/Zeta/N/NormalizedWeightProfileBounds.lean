/- Reading edition
Shows the normalized modified weight profiles are bounded by one, decrease in the level
index, and vanish beyond level r, hence form decreasing profiles bounded by one.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.I.InterpolatedLayerProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.NormalizedProfileBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.SieveParams.averagedWeightProfile

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem measurable_to_bounded_step4 (P : WeightSystem) (h η : ℝ) (j : ℕ) : Measurable (P.toBoundedStep h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem to_bounded_step_le_of_forall_le2 (P : WeightSystem) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.toBoundedStep h η j μ ≤ B := by
  unfold WeightSystem.toBoundedStep; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem is_decreasing_profile_to_bounded_step (P : WeightSystem) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    ZeroEstimates.IsDecreasingProfile m (P.toBoundedStep h η) := by
  refine ⟨measurable_to_bounded_step4 P h η, ⟨B, to_bounded_step_le_of_forall_le2 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold WeightSystem.toBoundedStep; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [WeightSystem.toBoundedStep, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem rounding_excess_le_one3 (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem rounding_excess_eq_zero_of_rank_le (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem rounding_excess_succ_le2 (i j : ℕ) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i (j + 1) k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem modified_weights_le_one (i j : ℕ) (k : ℤ) : modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k ≤ 1 := by
  unfold modifiedWeights
  split_ifs <;> first
      | exact rounding_excess_le_one3 i j k
      | exact le_refl _
      | exact zero_le

private theorem correction_le_twice_rank (i j : ℕ) (k : ℤ) :
    extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold extendedScaledWeights
  split_ifs
  · calc (r : ℝ≥0) * DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (rounding_excess_le_one3 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem modified_weights_eq_zero_of_rank_le (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k = 0 := by
  unfold modifiedWeights
  split_ifs <;> first
      | rfl
      | exact rounding_excess_eq_zero_of_rank_le hr i hj k
      | (exfalso; omega)

private theorem correction_eq_zero_of_rank_le (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k = 0 := by
  unfold extendedScaledWeights
  split_ifs <;> first
      | rfl
      | rw [rounding_excess_eq_zero_of_rank_le hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem modified_weights_succ_le (i j : ℕ) (k : ℤ) :
    modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (j + 1) k ≤ modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k := by
  unfold modifiedWeights
  split_ifs <;> first
      | exact rounding_excess_succ_le2 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem correction_succ_le (i j : ℕ) (k : ℤ) :
    extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (j + 1) k ≤ extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k := by
  unfold extendedScaledWeights
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (rounding_excess_succ_le2 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem normalized_profile_le_one (i l j : ℕ) (k : ℤ) : averagedWeightProfile.interpolatedProfile h η β r k₀ i l j k ≤ 1 := by
  unfold averagedWeightProfile.interpolatedProfile
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((segmentDegree β r - l : ℕ) : ℝ≥0) * modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k
        + extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k
      ≤ ((segmentDegree β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (modified_weights_le_one i j k) zero_le) (correction_le_twice_rank i j k)
    _ = ((segmentDegree β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem normalized_profile_succ_le (i l j : ℕ) (k : ℤ) :
    averagedWeightProfile.interpolatedProfile h η β r k₀ i l (j + 1) k ≤ averagedWeightProfile.interpolatedProfile h η β r k₀ i l j k := by
  unfold averagedWeightProfile.interpolatedProfile
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (modified_weights_succ_le i j k) zero_le) (correction_succ_le i j k)

private theorem normalized_profile_eq_zero_of_le (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    averagedWeightProfile.interpolatedProfile h η β r k₀ i l j k = 0 := by
  unfold averagedWeightProfile.interpolatedProfile
  rw [modified_weights_eq_zero_of_rank_le hr i hj k, correction_eq_zero_of_rank_le hr i hj k, mul_zero, zero_add, zero_div]

theorem weights_isDecreasingProfile {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    ZeroEstimates.IsDecreasingProfile n (segmentStepProfile h η β r k₀ i l) := by
  have hr : 0 < r := hN.one_le_r
  exact is_decreasing_profile_to_bounded_step _ n 1 (normalized_profile_le_one i l) (normalized_profile_succ_le i l)
    (fun j k hj => normalized_profile_eq_zero_of_le hr i l (le_trans hrn hj) k)

theorem weights_le_one {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    segmentStepProfile h η β r k₀ i l m μ ≤ 1 := by
  exact to_bounded_step_le_of_forall_le2 _ 1 (normalized_profile_le_one i l) m μ

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.NormalizedProfileBounds
