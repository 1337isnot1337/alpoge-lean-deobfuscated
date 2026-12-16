/- Reading edition
Proves that integrals of compactly supported smooth functions against a translation
measure are smooth, with derivatives obtained by differentiating under the integral sign.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates
import P.Varieties.C.ConvolutionIntegralEstimates

set_option autoImplicit false
namespace ProjectiveVarieties2.OperatorModel

theorem convolutionEstimates : ConvolutionEstimates := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => operatorBound.l2_norm_le_of_convolution_bound hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, operatorBound.contDiff_convolution3 hφ hc hf cf, operatorBound.integral_eq_zero_outside_thickening h0 hε⟩, fun y => (operatorBound.differentiableAt_and_fderiv_integral_comp_sub hφ hc hf cf y).2⟩⟩

end ProjectiveVarieties2.OperatorModel
