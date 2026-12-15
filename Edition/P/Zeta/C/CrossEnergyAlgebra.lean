/- Reading edition
Bounds box sums via Gram estimates and proves the cross energy is symmetric. Shows that
products of bounded, measurable, compactly supported weights over μ are integrable, giving
additivity of cross energy in its second argument.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.CrossEnergyAlgebra

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem dist_box_sq_le_of_gram_bounds {Z : Type*} [MetricSpace Z] [MetricCone Z] [CompleteCATZeroSpace Z] {u v z : Z} {A B C η δ : ℝ}
    (hu : norm2 u ^ 2 ≤ A + η) (hWitness : norm2 v ^ 2 ≤ B + η) (hz : norm2 z ^ 2 ≤ A + 2 * C + B + η)
    (huv : pairing2 u v ≤ C + δ) (hzu : A + C - δ ≤ pairing2 z u) (hGramZV : C + B - δ ≤ pairing2 z v) :
    dist (u ⊞₂ v) z ^ 2 ≤ 3 * η + 6 * δ := by
  have h1 := dist_sq_eq_norm_sq_sub_inner (u ⊞₂ v) z
  have h2 := normOf_box_sq u v
  have h3 := inner_box_left_of_compatible z u v
  rw [inner_comm (u ⊞₂ v) z] at h1
  rw [h1, h2]
  linarith

theorem crossEnergy_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : crossEnergy n a b = crossEnergy n b a := by
  unfold crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem integrable_weight_product_div {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m)) (hb : ∀ m, Measurable (b m))
    (hOneLeA3 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1) {lo : ℝ} (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (m : ℕ) : Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) lo).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) lo) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact ((((ha m).coe_nnreal_real).mul ((hb m).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (a m μ : ℝ) * b m μ / μ := div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : a m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) lo from hs m μ h)]
      have hALeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast hOneLeA3 m μ
      have hBLeOne : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      rw [div_eq_mul_inv]
      calc (a m μ : ℝ) * b m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
            gcongr
        _ = μ⁻¹ := by ring

theorem crossEnergy_add_right (n : ℕ) (a b c : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)))
    (hc : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * c m μ / μ) (volume.restrict (Set.Ioi 0))) :
    crossEnergy n a (b + c) = crossEnergy n a b + crossEnergy n a c := by
  unfold crossEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (hb m) (hc m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end ZetaTheory.PrimePowerApproximation.CrossEnergyAlgebra
