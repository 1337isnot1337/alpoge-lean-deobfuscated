/- Reading edition
Shows derivations with unit value on a uniformizer preserve integrality and that
derivative orders agree for any two uniformizers, giving the canonical divisor a
well-defined local order.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem ne_const_of_order_one2 (hC : orderConstZero) (P : Place5 k F) {z : F}
    (hz : P.order3 z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.valuation_order_zero] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem derivation_preserves_integral (hX : derivationLaurentCoeffs) (hR : memRingIffUpperTail) (P : Place5 k F) {t : F}
    (ht : P.order3 t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.OrderAtLeast3 0 f) :
    P.OrderAtLeast3 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem order_derivative_uniformizer_eq (hX : derivationLaurentCoeffs) (hO : derivationUnique) (hM : OrderMul)
    (hE : ExistsDerivationOfNonconstant) (hC : orderConstZero) (hR : memRingIffUpperTail) (Φ : Frame k F) (P : Place5 k F) {z t : F}
    (hz : P.order3 z = 1) (ht : P.order3 t = 1) : P.order3 (Φ.D z) = P.order3 (Φ.D t) := by
  obtain ⟨derivT, hDt⟩ := hE k F t (ne_const_of_order_one2 hC P ht)
  obtain ⟨derivZ, hDz⟩ := hE k F z (ne_const_of_order_one2 hC P hz)
  have hΦ : Φ.D z = Φ.D t * derivT z := by
    conv_lhs => rw [hO k F derivT Φ.D t hDt]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hMulEqOne : derivT z * derivZ t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F derivZ derivT z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, hDt]
  have hDtAtZNe : derivT z ≠ 0 := left_ne_zero_of_mul_eq_one hMulEqOne
  have hDzAtTNe : derivZ t ≠ 0 := right_ne_zero_of_mul_eq_one hMulEqOne
  have hOrderDtz : P.OrderAtLeast3 0 (derivT z) :=
    derivation_preserves_integral hX hR P ht derivT hDt (Or.inr (by rw [hz]; norm_num))
  have hgt : P.OrderAtLeast3 0 (derivZ t) :=
    derivation_preserves_integral hX hR P hz derivZ hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.order3 (derivT z) + P.order3 (derivZ t) = 0 := by
    rw [← hM k F P _ _ hDtAtZNe hDzAtTNe, hMulEqOne, P.order_one13 hM]
  have h1 := (P.upperTail_iff_of_ne_zero hDtAtZNe).mp hOrderDtz
  have h2 := (P.upperTail_iff_of_ne_zero hDzAtTNe).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.derivation_ne_zero_of_order_one3 hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 hDtAtZNe]
  omega

theorem canonical_divisor_local_order : CanonicalOrderStep := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [Divisor2.assemble_apply _ (hF k F Φ)]
  rw [order_derivative_uniformizer_eq hX hO hM hE hC hR Φ P (P.order_uniformizer hP) hz]

end ArithmeticCore.ValuedFunctionFields
