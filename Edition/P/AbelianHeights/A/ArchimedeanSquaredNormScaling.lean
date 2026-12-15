/- Reading edition
Shows that scaling a top form model by a nonzero scalar multiplies its archimedean squared
norm by the squared absolute value of the embedded scalar.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory

theorem arch_sq_norm_smul : archSqNormSmul := by
  intro g L K _ _ _ m c hc s
  change ∫⁻ z : Fin g → ℂ, ∑' φ : {φ : m.ring →+* ℂ //
      φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
      (‖φ.1 (algebraMap L m.ring c * m.coeff)‖₊ : ENNReal) ^ 2 = _
  rw [ImportedTopFormModel.archSqNorm2,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun φ => ?_
  have hc' : φ.1 (algebraMap L m.ring c) = s c := by
    exact RingHom.congr_fun φ.2.1 c
  rw [map_mul, hc', nnnorm_mul, ENNReal.coe_mul, mul_pow]

end ArithmeticCore.AbelianHeights2
