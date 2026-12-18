/- Reading edition
Identifies two logarithmic Jacobian conventions via transposition and computes the
logarithmic Jacobian of a triangular perturbation of a transcendence basis as the inverse
product of its entries.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.V.ValuationLogDerivativeBounds
set_option autoImplicit false

namespace DerivationHeights.Val
open IntermediateField BoundContext Submodule Function Finset
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {D : Fin n → Derivation k L L} {O : ValuationSubring L} {a h : L}
theorem logJacobian_eq_transpose (D : Fin n → Derivation k L L) (u : Fin n → L) : logJacobianDet2 D u = hLabel D u :=
  (Matrix.det_transpose _).symm
theorem logJacobian_eq_inv_prod_of_triangular [CharZero k] {y z : Fin n → L} (c : DualTranscendenceBasis k D y) (h : ∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) :
    hLabel D z = (∏ j, z j)⁻¹ := by
  have e : ∀ a j, j ≤ a → D a (z j) = if a = j then 1 else 0 := fun a j l => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    (derivation_mem_supported (D a) _ ⊤ (Set.subset_univ _) ⊥ (Set.forall_mem_image.2 fun m u => (c.dual a m).trans (if_neg (u.trans_le l).ne'))
      trivial (h j).2))).symm.trans (c.dual a j)
  rw [← logJacobian_eq_transpose, logJacobianDet2, Matrix.det_of_upperTriangular fun a j l => by rw [Matrix.of_apply, e a j l.le, if_neg (show a ≠ j from l.ne'), zero_div], ← prod_inv_distrib]
  exact prod_congr rfl fun j _ => by rw [Matrix.of_apply, e j j le_rfl, if_pos rfl, one_div]

theorem local_log_approx_and_separation_of_algebraic_approx (logJacobian_approx_holds : ExistsAlgebraicApproximation) : LocalLogApproximationAndSeparation := fun k L _ _ _ _ _ n D y cr E A r l l' l'' g s s' b hy hg hs hs' hb hSpec s0 reg w => by
  simp only [logJacobian_eq_transpose]
  refine exists_unit_logJacobian_bound cr.tb cr.dual hy hg hs hs' hb hSpec s0 (fun a x m => ?_) (fun j O o ne => ?_) w
  · obtain ⟨x, e⟩ := mem_one.1 (derivation_mem_supported (D a) _ E (Set.range_subset_iff.2 hy) 1 (Set.forall_mem_range.2 fun i =>
      mem_one.2 ⟨if a = i then 1 else 0, by rw [cr.dual]; split_ifs <;> rfl⟩) m (cr.tb.isAlgebraic_field.1 x))
    exact e ▸ x.2
  obtain ⟨z, hz, lt⟩ := logJacobian_approx_holds k L n D y cr _ A l s hSpec (reg j) O o ne
  refine ⟨z, (logJacobian_eq_inv_prod_of_triangular cr hz).trans_ne (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => (hz j).1)), ?_⟩
  rw [logJacobian_eq_inv_prod_of_triangular cr hz, div_inv_eq_mul]
  exact lt

end
end DerivationHeights.Val
