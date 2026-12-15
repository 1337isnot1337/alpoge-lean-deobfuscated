/- Reading edition
Constructs a nonzero element giving a uniform valuation comparison between Jacobian
expressions over an embedded field and its algebraically closed extension.
-/

import P.AdditionalResults.D.DerivationsOnTranscendenceBases
import P.AdditionalResults.V.ValuationLogDerivativeBounds
set_option autoImplicit false

namespace DerivationHeights.Frame2

theorem move : ValuationLowerBound3 := by
  intro E L σ _ hField _ _ _ _ _ ψ Z D₀ n D y hYTrans cr hy
  let _ := ψ.toAlgebra
  have := hYTrans.fin
  have hZBasis : IsTranscendenceBasis ℚ Z := hYTrans.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, hDual, hj⟩ := LogJacobianComparison.isAlgebraic_and_exists_det_eq_algebraMap hZBasis hYTrans.dual cr.tb cr.dual hy
  refine ⟨j, hDual, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have hTb := LogJacobianComparison.isTranscendenceBasis_of_valuation cr.tb u0 ht hw
  obtain ⟨u', hUSpec, h1, h2, pr⟩ := LogJacobianComparison.representativeOrZero hZBasis e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (frameExistence_holds E σ u' hField.fg hUSpec).1
  refine ⟨LogJacobianComparison.ne_zero_of_logJacobian_ne_zero2 hTb cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (LogJacobianComparison.valuation_det_le_of_transcendenceBasis hTb hk u0 ht hw (fun N K h c hc => ?_) e hUSpec hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.pairModel_property (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end DerivationHeights.Frame2
