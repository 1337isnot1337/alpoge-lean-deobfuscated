/- Reading edition
Derives coordinate descriptions from chart kernel descriptions by computing base-changed
chart inclusions of ratios as quotients of baseline ratio units.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps
public import P.AbelianHeights.L.LaurentChartsAndGradedCechGluing

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem chartBaseChange_ratio_eq_units {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (chartToRatioAlgebra B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, coord_div_coord_mem_chart y a c⟩ : chart2 B y c)) =
      ((baseChangeRatioUnit B T hy o c)⁻¹ * baseChangeRatioUnit B T hy o a : (T ⊗[B] ratioAlgebra B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseChangeRatioUnit, baseChangeRatioUnit, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [chartToRatioAlgebra, coordRatioUnit, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem chartBaseChange_origin_ratio {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (chartToRatioAlgebra B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, coord_div_coord_mem_chart y a o⟩ : chart2 B y o)) = baseChangeRatioUnit B T hy o a := by
  rfl

theorem coordinatesFromKernelSteps_holds : coordinatesFromKernelSteps := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (chartToRatioAlgebra B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [chartBaseChange_origin_ratio hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, coord_div_coord_mem_chart y a c⟩ : chart2 B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [chartBaseChange_ratio_eq_units hy o c, Units.val_mul]
      rw [aeval_mul_of_is_homogeneous7 hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (coordinateRelationIdeal2 B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end ArithmeticCore.AbelianHeights2.LogChartPatching
