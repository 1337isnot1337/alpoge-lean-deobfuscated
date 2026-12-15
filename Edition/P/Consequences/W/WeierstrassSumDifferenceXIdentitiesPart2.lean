/- Reading edition
Computes the sum and product of the x-coordinates of P + Q and P − Q after clearing the
squared difference of the original x-coordinates.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
theorem x_add_sub_sum_and_product {K : Type} [Field K] (W : WeierstrassCurve K) {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    ((P + Q).xRep 0 + (P - Q).xRep 0) * (P.xRep 0 - Q.xRep 0) ^ 2 =
        xSumNumerator W (P.xRep 0) (Q.xRep 0) ∧
      (P + Q).xRep 0 * (P - Q).xRep 0 * (P.xRep 0 - Q.xRep 0) ^ 2 =
        xProductNumerator W (P.xRep 0) (Q.xRep 0) := by
  rcases P with _ | ⟨poly_X2, lift6, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨xQ, yQ, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  have h₁ : (Affine.Point.some poly_X2 lift6 hP' + .some xQ yQ hQ').xRep 1 = 1 := by
    rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx]; rfl
  have h₂ : (Affine.Point.some poly_X2 lift6 hP' - .some xQ yQ hQ').xRep 1 = 1 := by
    rw [Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]; rfl
  obtain ⟨c, -, h⟩ :=
    Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x (.some poly_X2 lift6 hP') (.some xQ yQ hQ')
  rw [Affine.Point.addSubMap_sym2x_some_some, Affine.Point.sym2x_eq, h₁, h₂] at h
  have e₀ := congrFun h 0
  have e₁ := congrFun h 1
  have e₂ := congrFun h 2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, mul_one, one_mul, Pi.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val] at e₀ e₁ e₂
  subst e₂
  refine ⟨?_, ?_⟩
  · rw [xSumNumerator, ← e₁]
    ring
  · rw [xProductNumerator, ← e₀]
    ring

end ArithmeticResults
