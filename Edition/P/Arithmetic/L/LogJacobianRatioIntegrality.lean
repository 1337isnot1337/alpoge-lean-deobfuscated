/- Reading edition
Expresses the log Jacobian as a scaled derivation determinant, proves nonvanishing for
unit inputs matching chart derivatives, and shows ratios of such log Jacobians lie in the
valuation ring.
-/

module
public import P.Arithmetic.V.ValuationCentersOnCharts
public import P.Arithmetic.I.IntegralLogarithmicDerivatives
public import P.Arithmetic.M.MaximalMinorIntegrality

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
open StatementData

private theorem log_jacobian_eq_det (P : Pair) (u : Fin P.n → P.K) :
    P.logJacobian2 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.basisOfQDerivations j (u i)).det := by
  rw [Pair.logJacobian2, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem log_jacobian_eq_chart_det (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.basisOfQDerivations j (u i) = P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)) :
    P.logJacobian2 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)).det := by
  rw [log_jacobian_eq_det]
  simp only [hdu]

theorem log_jacobian_ne_zero_of_units (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.basisOfQDerivations j (u i) = P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)) : P.logJacobian2 u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [log_jacobian_eq_chart_det P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem log_jacobian_ratio_mem (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (hMaxDet : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.basisOfQDerivations j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.basisOfQDerivations j (u i) = P.basisOfQDerivations j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.chart2 b, O.valuation s = 1 ∧ s * w i ∈ P.chart2 b) :
    P.logJacobian2 w / P.logJacobian2 u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => mem_valuation_of_mem_chart P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, hsSpec⟩ := hws i
    exact log_derivative_integral_combination O (fun l => P.x l / P.x b) hA hs hs₁ hsSpec (hw i)
  choose C hConst hC using hc
  have hDetFormula : P.logJacobian2 w = (Matrix.of fun i j => ∑ l, C i l * P.basisOfQDerivations j (P.x l / P.x b)).det := by
    rw [Pair.logJacobian2]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.basisOfQDerivations j)
  have hmem :=
    det_div_max_minor_mem O (fun l j => P.basisOfQDerivations j (P.x l / P.x b)) σ₀ hMaxDet h₀ C hConst
  have hProdMem : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hDetFormula, log_jacobian_eq_chart_det P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem hProdMem hmem

end ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
