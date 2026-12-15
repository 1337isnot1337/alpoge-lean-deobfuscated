/- Reading edition
Computes the entries of cone tables and proves they are decreasing and moduli-dominated,
then combines these facts to show capped and deficit weight tables satisfy all needed
properties.
-/

module

public import P.Zeta.V.ValuationCompatibleWeights

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ValuationCompatibleWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

private theorem cone_table_apply {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    descendingProfileFamily r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [descendingProfileFamily, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem decreasing_cone_table {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (hTableCondition : ∀ μ, f μ ≤ a) : IsDecreasingTable n (descendingProfileFamily r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show descendingProfileFamily r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (cone_table_apply f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [cone_table_apply]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact hTableCondition μ
    · exact zero_le
  · rw [cone_table_apply, cone_table_apply]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [cone_table_apply]
    have h : ¬ m < r := by omega
    simp [h]

private theorem moduliDominated_cone_table (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : isModuliDominated p (descendingProfileFamily r r f) := by
  intro i j μ _
  rw [cone_table_apply, cone_table_apply]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem capped_weight_table_properties {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    IsDecreasingTable n (descendingProfileFamily r r (cappedLinearWeight a k 𝒥)) ∧ isModuliDominated p (descendingProfileFamily r r (cappedLinearWeight a k 𝒥)) ∧
      IsDecreasingTable n (descendingProfileFamily r r (linearDeficitWeight a k 𝒥)) ∧ isModuliDominated p (descendingProfileFamily r r (linearDeficitWeight a k 𝒥)) ∧
      isGapBounded p (fun μ => ((k : ℝ) * μ).toNNReal) (descendingProfileFamily r r (cappedLinearWeight a k 𝒥)) ∧
      (k = 0 → descendingProfileFamily r r (cappedLinearWeight a k 𝒥) = 0) ∧
      descendingProfileFamily r r (cappedLinearWeight a k 𝒥) + descendingProfileFamily r r (linearDeficitWeight a k 𝒥) = a • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (cappedLinearWeight a k 𝒥) ∧ Measurable (linearDeficitWeight a k 𝒥) := by
  classical
  have hIndicatorMeasurable : Measurable (cappedLinearWeight a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator hMeasurable3
  have hrm : Measurable (linearDeficitWeight a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator hMeasurable3
  have hca : ∀ μ, cappedLinearWeight a k 𝒥 μ ≤ a := by
    intro μ
    rw [cappedLinearWeight, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have hIndicatorLeMul : ∀ μ, cappedLinearWeight a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [cappedLinearWeight, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, linearDeficitWeight a k 𝒥 μ ≤ a := by
    intro μ
    rw [linearDeficitWeight, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨decreasing_cone_table hrn hIndicatorMeasurable a hca, moduliDominated_cone_table p _, decreasing_cone_table hrn hrm a hra, moduliDominated_cone_table p _, ?_, ?_, ?_,
    hIndicatorMeasurable, hrm⟩
  · intro i j μ _
    rw [cone_table_apply, cone_table_apply]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact hIndicatorLeMul μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [cone_table_apply]
    simp [cappedLinearWeight, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [cone_table_apply, cone_table_apply, cone_table_apply]
    have key : cappedLinearWeight a k 𝒥 μ + linearDeficitWeight a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [cappedLinearWeight, linearDeficitWeight, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [cappedLinearWeight, linearDeficitWeight, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end ZetaTheory.Filter.ValuationCompatibleWeights
