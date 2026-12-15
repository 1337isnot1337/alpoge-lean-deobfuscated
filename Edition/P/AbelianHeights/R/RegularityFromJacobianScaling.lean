/- Reading edition
Proves regularity of models from Jacobian scaling, using that multiplying a positive
finite measure by the squared norm of a nonzero complex number stays positive and finite.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private theorem sq_norm_mul_pos_finite {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem regular_of_jacobian_scaling : regularOfJacobianScaling := by
  intro hGrowth hClosed hRealization hDeltaBound hNull hNormAux g
  obtain ⟨M₀, hM2, hGrowthAux⟩ := hGrowth g
  refine ⟨M₀, hM2, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ hZeta2 F _ _ ρ hρ m m' a ha hAux2 hreg s
  obtain ⟨τ', σ, ε, hSpec⟩ := hGrowthAux M hM hdvd τ hτ L i y hy hζ hZeta2 F ρ hρ s
  obtain ⟨hS, hε, hSigma, -, -, hsep⟩ := id hSpec
  have h0 : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h
    apply hNull g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := hDeltaBound g M hM L F ρ s τ' σ ε m' hS hε hSigma hsep hreg
  have hdm := hClosed g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε hSigma hAux2
  have hra := hRealization g M L F ρ s τ' σ ε hS hε hSigma a
  have hm : ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := hNormAux g M hM L F ρ s τ' σ ε m' c' hSpec h0 hc'
  have e2 := hNormAux g M hM L F ρ s τ' σ ε m (s a * c') hSpec h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact sq_norm_mul_pos_finite hsa hpos hlt

end ArithmeticCore.AbelianHeights2
