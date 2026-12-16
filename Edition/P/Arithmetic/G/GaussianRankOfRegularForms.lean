/- Reading edition
Bounds the Gaussian rank of regular forms by twice the squared coordinate count using
shifted coordinate ratios that are valuation units with unchanged derivatives.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Arithmetic.R.RegularChartCoordinates
public import P.Arithmetic.R.RegularFunctionsAtValuationCenter
public import P.Arithmetic.N.NonzeroShiftDerivationMinor
public import P.Arithmetic.L.LogJacobianRatioIntegrality

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open StatementData ArithmeticCore.EffectiveHeights.RegularGaussianRankBound

private theorem sum_prod_div_pow_eq_sum_prod_div {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem exists_unit_shift_preserving_derivs (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (chartCoord P (chartIndexEquiv P.M (e, b, i))) = 1 ∧
      ∀ j, P.basisOfQDerivations j (chartCoord P (chartIndexEquiv P.M (e, b, i))) = P.basisOfQDerivations j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [chartCoord_ratio]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [chartCoord_one_add_ratio]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem regular_gaussian_rank_bound : RegularGaussianRankBound := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, hfRest⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, chartCoord P, chartCoord_quot_of_size P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := exists_chart_prime_valuation_eq_one P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := exists_chart_minor_det_ne_zero P b
  obtain ⟨σ₀, hMax⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := hMax σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => exists_unit_shift_preserving_derivs P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => chartIndexEquiv P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((chartCoord P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.basisOfQDerivations j ((chartCoord P ∘ I) i) = P.basisOfQDerivations j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, log_jacobian_ne_zero_of_units P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := hfRest i b q
  rw [← div_div, heq, sum_prod_div_pow_eq_sum_prod_div]
  refine sum_mem fun a _ =>
    mul_mem (regular_mem_valuation_ring P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => unit_off_valuation_eq_one P O b hQ hx q hq hj (hw a l i)
  exact log_jacobian_ratio_mem P O b hQ hx σ₀ hMax h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end ArithmeticCore.EffectiveHeights
