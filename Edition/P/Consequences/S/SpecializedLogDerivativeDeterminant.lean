/- Reading edition
Records basic specialization identities for zero, one and inverses, then shows a
specialized determinant of logarithmic derivatives factors as a product of diagonal
logarithmic derivative values.
-/

module
public import P.Consequences.T.TriangularDerivativesAndPointSelection

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open ArithmeticCore.V

private lemma val_zero4 {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F) : z.val 0 = 0 := by
  rw [RationalPoint2.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma val_one4 {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F) : z.val 1 = 1 := by
  rw [RationalPoint2.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma val_mul9 {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [RationalPoint2.val, RationalPoint2.val, RationalPoint2.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma val_inv3 {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, val_zero4, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← val_mul9 z ha hi, mul_inv_cancel₀ h0, val_one4]
    exact eq_inv_of_mul_eq_one_right hmul

theorem specialized_log_deriv_det : TriangularLogDerivativeDeterminant := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      val_mul9 z ((hA i).2.2 i) (hA i).2.1,
      val_inv3 z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have hZeroTerm : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, hZeroTerm, val_zero4, zero_div]

end ArithmeticResults.Curves2
