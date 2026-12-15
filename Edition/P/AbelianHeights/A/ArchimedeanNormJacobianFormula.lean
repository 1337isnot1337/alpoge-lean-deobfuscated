/- Reading edition
Combines growth, multiplicativity, realization, discriminant and nullity hypotheses to
derive an equality for archimedean squared norms through a Jacobian-type formula.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

theorem archSqNorm_eq_of_jacobian : archSqNormEqOfJacobianFormula := by
  intro hGrowth hMul hRealization hDeltaBound hNull hNormAux g
  obtain ⟨M₀, hM2, hGrowthAux⟩ := hGrowth g
  refine ⟨M₀, hM2, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ hInput F _ _ ρ hcone m m' hreg hRegAux s
  obtain ⟨τ', σ, ε, hp⟩ := hGrowthAux M hM hdvd τ hτ L i y hy hζ hInput F ρ hcone s
  obtain ⟨hτ', hε, hParam, -, -, hsep⟩ := id hp
  have hRhoXNe : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h
    apply hNull g M hM L i τ hτ
    unfold isThetaRealization at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := hDeltaBound g M hM L F ρ s τ' σ ε m' hτ' hε hParam hsep hreg
  have hTripleFormEq : m.tripleForm = (1 : thetaFunctionField hM ρ) • m'.tripleForm := by
    rw [one_smul]
    exact hRegAux
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε hParam hTripleFormEq
  have h1 := hRealization g M L F ρ s τ' σ ε hτ' hε hParam 1
  have hc : ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz hEvalOne7 hcz
    have hOneCast : ((1 : thetaFunctionField hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, hOneCast, hEvalOne7, map_one, one_mul]
  rw [hNormAux g M hM L F ρ s τ' σ ε m c' hp hRhoXNe hc, hNormAux g M hM L F ρ s τ' σ ε m' c' hp hRhoXNe hc']

end ArithmeticCore.AbelianHeights2
