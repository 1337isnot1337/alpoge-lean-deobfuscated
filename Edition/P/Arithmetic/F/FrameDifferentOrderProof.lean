/- Reading edition
Proves frames have nonconstant coordinate and that their weight at each place equals the
order of a nonzero affine shift of the coordinate minus one, using characteristic zero.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem frame_different_order : FrameDifferentOrderStep := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.charZero3
  have hz := P.order_uniformizer cl.valNeZero
  set z := P.uniformizer5
  have hZNeZero : z ≠ 0 := ne_zero_of_order_ne_zero2 (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 P hz
  have keep : ∀ f, P.OrderAtLeast3 0 f → P.OrderAtLeast3 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.hMemIff k F P _).1 ((cl.latticeFrame k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.hMemIff k F P _).2 hf))
  have hinv : P.order3 (X.D z)⁻¹ = X.K P := by rw [P.valuation_order_inv cl.existence3 hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.upperTail_iff_of_ne_zero (inv_ne_zero hD), hinv] at this
  · have hDerivAffine : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn hDerivAffine
    have ht : t ≠ 0 := ne_zero_of_order_ne_zero2 hn
    obtain ⟨s, hs0, hs, hTFactor⟩ : ∃ s, s ≠ 0 ∧ P.order3 s = 0 ∧ t = z ^ P.order3 t * s := by
      refine ⟨t / z ^ P.order3 t, div_ne_zero ht (zpow_ne_zero _ hZNeZero), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ hZNeZero)).symm⟩
      rw [P.order_div9 cl.existence3 ht (zpow_ne_zero _ hZNeZero), P.order_zpow2 cl.existence3 hZNeZero, hz]
      ring
    generalize P.order3 t = n at hn hTFactor
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← hDerivAffine, hTFactor, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.order3 (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.order_const_mul cl.existence3 cl.valZero hn', cl.existence3 k F P _ _ (zpow_ne_zero _ hZNeZero) hs0,
        P.order_zpow2 cl.existence3 hZNeZero, hz, hs]
      ring
    rw [← hinv, ← P.order_const_mul cl.existence3 cl.valZero hu, e]
    rcases P.bounded_mul67 cl.existence3 (Or.inr (le_refl (P.order3 (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.order_zpow2 cl.existence3 hZNeZero, hz] at h
      rw [P.order_add_eq_left_of_lt2 cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ hZNeZero) hs0)) (by omega), h1]

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
