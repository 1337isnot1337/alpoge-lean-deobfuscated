/- Reading edition
States that the target statement follows from the listed auxiliary inputs together with an
orbit transitivity hypothesis on period points.
-/

import P.PureShimura.S.StructureMatrixOrbitFiniteness
set_option autoImplicit false

noncomputable section
namespace PureShimura2.R
open Matrix PureShimura2.L
open Siegel2 (intMatrixToReal2 LaurentPoly)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice2 n} {y z : Vec2 n ℝ}

theorem reduce2 (reduceModHom : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (isActiveSlot : orbitTransitivityUpToScale) : AdaptedPolynomialBasis := fun D => by
  obtain ⟨c, hc, H⟩ := finite_order_congruent_four_eq_id reduceModHom routing_lower_bound D.n
  choose P χ w using fun y : D.X => H _ (PrimeFiltrationFamily.twisted_killing_posDef y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * mulSpec D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → harm D.L (P a * (P b)⁻¹).1 := fun a b e => isHom_iff_structureMatrix.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => isHom_intMatrixToReal (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z hOneLeZ2 dvd_of_hat_eq_zero hBaseEq8 using fun y => isActiveSlot _ _ _ D.mem _ ((h1 y).periodPoints2 (cast_integral_matrix_inv_products _).1 D.mem)
  have hComponentProperty := fun y => (hBaseEq8 y).symm ▸ exp_ad_mem_hermitianDomain (Y y) (mem_connectedComponentIn (hOneLeZ2 y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((finite_conjugated_structure_matrices mulVec_eq_zero_of_det_ne_zero hFrame7 D hc).prod ((finite_fiber2 D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨hOneLeZ2 y, dvd_of_hat_eq_zero y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, hRemainingEq⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (cast_integral_matrix_inv_products (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : hgZero2 ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := inv_mulVec_mem_domain (h1 x) (cast_integral_matrix_inv_products _).1 D.mem (hComponentProperty x) (e2 ▸ hComponentProperty ⟨y, hy⟩)
    rwa [mulVec_mulVec, intMatrixToReal2, ← cast_integral_matrix_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have hPRatioSpec : IsAut2 D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => mulVec_mem_domain_of_translate (isHom_intMatrixToReal a) i D.mem m h) fun v h =>
      ⟨_, inv_mulVec_mem_domain (isHom_intMatrixToReal a) i D.mem m h, by rw [act2, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨hPRatioSpec, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    PrimeFiltrationFamily.arithmetic_action_mem_domain hPRatioSpec hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun hRemainingEq p) k).symm) _
  · have e : hgZero2 ℝ (P x) = hgZero2 ℝ (P x * (P ⟨y, hy⟩)⁻¹) * hgZero2 ℝ (P ⟨y, hy⟩) := by rw [← cast_integral_matrix_mul, inv_mul_cancel_right]
    have k := (isHom_intMatrixToReal a).killingMatrix2 i
    have t := (isHom_intMatrixToReal a).twistMatrix (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (hgZero2 ℝ (P x))ᵀ * -(killingMatrix2 D.L ℝ * twistMatrix D.L (intMatrixToReal2 _ *ᵥ y)) * hgZero2 ℝ (P x) = (hgZero2 ℝ _)ᵀ * -(killingMatrix2 D.L ℝ * twistMatrix D.L y) * hgZero2 ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, intMatrixToReal2]
    rw [← mul_assoc (hgZero2 ℝ _⁻¹), (cast_integral_matrix_inv_products _).2, one_mul]

end PureShimura2.R
