/- Reading edition
Proves the change of chart law for tensors under the standing direction hypotheses,
extracting a nonvanishing scaling witness from the canonical frame data and transporting
valuations along it.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.T.TangentDerivationsAndChartMinors

open MvPolynomial Matrix

namespace ProjectiveVarieties2

open TangentFrames2 in
theorem tensor_chart_change_law : DirectionsIncluded → TensorChartChangeLaw := by
  intro o N n a b e d k A L J _ _ _ _ _ φ G γ l S x D hG can on x1 hD du
  obtain ⟨w, c, -, sp, c0, val⟩ := can.2 L φ x on.1 on.2
  obtain ⟨p, hp⟩ := trans (w := w) (w' := Fin.cons x fun i m => D i (x m))
    (Fin.cases (sp.symm.subset (self_mem_tangent_of_homogeneous o.gen hG on)) fun i => sp.symm.subset (derivation_mem_tangent on (D i) (hD i)))
  have e1 := (hp _).symm.trans (det_cons_eq_pow_mul_det_quotients D (x1.trans_ne one_ne_zero) S)
  rw [show (of fun i j => D i (x (S j) / x l)) = 1 from Matrix.ext fun i j => by rw [of_apply, x1, div_one, du, one_apply],
    x1, one_pow, det_one, mul_one] at e1
  have d0 := right_ne_zero_of_mul_eq_one e1
  have v1 : eval₂ φ x (diagonalChartPolynomial γ l S) = c * (of fun i j => w i ((Fin.cons l S : Fin (n + 1) → _) j)).det ^ a :=
    (val l _).trans (by rw [x1, one_pow, mul_one, Finset.prod_const, Finset.card_fin])
  refine ⟨v1.trans_ne (mul_ne_zero c0 (pow_ne_zero _ d0)), fun D' h z => congrFun (eq_zero_of_mem_span_of_det_ne_zero d0 (sp.symm.subset (derivation_mem_tangent on D' h))
    (Fin.cases ((congrArg D' x1).trans D'.map_one_eq_zero) z)), fun l' S' h => ?_⟩
  have e2 := (hp _).symm.trans (det_cons_eq_pow_mul_det_quotients D h S')
  have v2 := ((o.derivationBase N n a e A L γ φ x w).2.2 b _ can).1 c (x l')⁻¹ val l' fun _ => Fin.cons l' S'
  have hDetSmul := det_smul (of fun i j => w i ((Fin.cons l' S' : Fin (n + 1) → _) j)) (x l')⁻¹
  rw [Fintype.card_fin] at hDetSmul
  rw [Finset.prod_const, Finset.card_fin, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h, one_pow, mul_one] at v2
  replace v2 : eval₂ φ ((x l')⁻¹ • x) (diagonalChartPolynomial γ l' S') = _ := v2.trans (congrArg (fun z => (x l')⁻¹ ^ b * c * z ^ a) hDetSmul)
  rw [v2, v1, mul_assoc c, ← mul_pow]
  generalize (of fun i j => w i ((Fin.cons l' S' : Fin (n + 1) → _) j)).det = u at e2 ⊢
  generalize (of fun i j => w i ((Fin.cons l S : Fin (n + 1) → _) j)).det = u' at e1 ⊢
  generalize (of fun i j => D i (x (S' j) / x l')).det = v at e2 ⊢
  have hScaleEq : (x l')⁻¹ ^ (n + 1) * u = u' * v := by
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h)]
    linear_combination u' * e2 - u * e1
  have hPowCancel : (x l')⁻¹ ^ b * x l' ^ b = 1 := by rw [← mul_pow, inv_mul_cancel₀ h, one_pow]
  rw [hScaleEq]
  linear_combination c * (u' * v) ^ a * hPowCancel

end ProjectiveVarieties2
