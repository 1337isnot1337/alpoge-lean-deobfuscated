/- Reading edition
Assembles three hypotheses into an agreement statement, extracting per-genus constants
from each premise and combining them with a doubled constant to produce the required
uniform bound.
-/

module
public import P.AbelianHeights.T.ThetaModulusRecoveryStatementsPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

theorem agreement_of_component_bounds : ThetaVectorImageReduction := by
  intro hBound70 hT hC g
  obtain ⟨K, hK, hBound70⟩ := hBound70 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hDivEq τ₁ τ₂ h₁ h₂ hTauSpec z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := hBound70 M hM (dvd_trans ⟨K₂, rfl⟩ hDivEq) τ₁ τ₂ h₁ h₂ hTauSpec
  have hTwoDvdM : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hDivEq
  obtain ⟨ε, hEps, hEpsSpec⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ hDivEq) hTwoDvdM γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := hEpsSpec τ₁ h₁
  obtain ⟨κ, hκ, hKappaSpec⟩ := hTauSpec
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', hcFirst, hcSecond⟩ := hC g M τ₁ c hM hTwoDvdM h₁
    have e₁ := congrFun hKappaSpec c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [thetaConstant, Pi.smul_apply, smul_eq_mul] at e₁ hcSecond
    rw [hEps c c' hcFirst]
    apply mul_right_cancel₀ hcSecond
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end ArithmeticCore.AbelianHeights2
