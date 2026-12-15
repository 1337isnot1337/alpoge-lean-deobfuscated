/- Reading edition
Constructs a bounded finite chart cover whose extended images lie in a slightly enlarged
punctured polydisc and have diameter at most 1/R.
-/

import P.SpecialPoints.Z.ZetaCoefficientPolynomialCalculus
import P.SpecialPoints.M.MonomialChartRefinement

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.MonomialChartRefinement
open MvPolynomial Matrix Finset
open scoped Classical

theorem small_diameter_chart_cover : SmallDiameterChartRefinement := fun s ζ F R o B a n => by
  have up : ∀ {x j}, x ≤ A j R → j ≤ 9 → x ≤ F^[1] R := fun p l => o.le_iterate_succ_of_level_bound (k := 0) p l
  have hRPos : 0 < R := lt_of_lt_of_le (by decide) B
  have N2 : 4004000 * R ≤ A 2 R := Setup6.segmentProfile B (Setup6.segmentProfile (a := 2002) (b := 2000) B (Setup6.constantLift B (by decide)) (Setup6.constantLift B (by decide))) (Setup6.standardProductBasis le_rfl)
  have hA3Bound : 4004000 * R + 2 ≤ A 3 R := Setup6.ad B N2 (Setup6.constantLift B (by decide))
  have hCastNeZero : ((4004000 * R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hFamily := fun t => withinBounds.normalized_affine_bounds (t := t) hRPos
  generalize 4004000 * R = N at *
  let T := Fintype.piFinset fun _ : Fin a => (Icc (-A 3 R : ℤ) (A 3 R) ×ˢ Icc (-A 3 R : ℤ) (A 3 R) ×ˢ range 2003).filter (withinBounds N)
  refine ⟨#T, up (j := 8) ?_ (by decide), fun _ => a, fun i w j => (gaussianCenter ((T.equivFin.symm i).1 j) + ((T.equivFin.symm i).1 j).2.2 * w j) / N,
    fun i => ?_, fun p m => ?_⟩
  · have b : A 3 R + 1 + A 3 R ≤ A 5 R := Setup6.ad B (Setup6.ad B le_rfl (Setup6.constantLift B (by decide))) (Setup6.up le_rfl)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine Setup6.scale2 B ((card_filter_le _ _).trans ?_) (Setup6.standardProductBasis n)
    rw [card_product, card_product, Int.card_Icc, card_range, show ((A 3 R : ℤ) + 1 - -A 3 R).toNat = A 3 R + 1 + A 3 R by omega]
    exact Setup6.segmentProfile B (Setup6.up b) (Setup6.segmentProfile B b (Setup6.constantLift B (by decide)))
  · have k : ∀ j, withinBounds N ((T.equivFin.symm i).1 j) := fun j => (mem_filter.1 (Fintype.mem_piFinset.1 (T.equivFin.symm i).2 j)).2
    beta_reduce
    generalize (T.equivFin.symm i).1 = t at k ⊢
    obtain ⟨L, l, d⟩ := exists_affine_chart_fderiv (fun j => gaussianCenter (t j)) (e := fun j => (t j).2.2) (fun j => Nat.cast_ne_zero.2 (k j).1.ne') hCastNeZero
    have n' := up (Setup6.standardProductBasis (j := 0) n) (by decide)
    refine ⟨⟨⟨n', n', a, n', _, ⟨fun x _ => (d x).1, fun i j => ⟨C (L (Pi.single j 1) i), by simp, fun x _ => by
      rw [eval_C]; exact congrArg (· (Pi.single j 1) i) (d x).2⟩⟩, fun j => ⟨_, (((((((HasBoundedPolynomialLift.nat_cast N).mul (.X none)).sub2
        ((HasBoundedPolynomialLift.nat_cast (t j).2.2).mul (.X (some j)))).sub2 ((HasBoundedPolynomialLift.int (t j).1).mono (Nat.zero_le _) le_rfl)).pow 2).add
          (((HasBoundedPolynomialLift.int (t j).2.1).pow 2).mono (Nat.zero_le _) le_rfl))).to_uniform_bound (up (Setup6.constantLift (j := 0) B (by decide)) (by decide))
            (up (j := 6) ?_ (by decide)), fun z => ?_, fun x _ => ?_⟩, fun j => ⟨j, fun _ _ => rfl⟩⟩, fun x _ => by rw [(d x).2]; exact l⟩,
      fun x m j => (hFamily _ (k j) (m j) (m j).2).1, fun x m y m' =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (hFamily _ (k j) (m j) (m' j).2).2⟩
    · rw [mul_one, mul_one]
      exact Setup6.ad B (Setup6.scale2 B (Setup6.ad B (Setup6.ad B N2 (Setup6.constantLift B ((k j).2.1.trans (by decide)))) ((k j).box.1.trans hA3Bound)) (Setup6.constantLift B (by decide)))
        (Setup6.scale2 B (Setup6.up ((k j).box.2.trans hA3Bound)) (Setup6.constantLift B (by decide)))
    · have := congrArg (eval fun o : Option (Fin a) => o.elim ((((t j).1 : ℂ) + 1) / N) 0) z
      simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, Pi.zero_apply, mul_zero, sub_zero,
        mul_div_cancel₀ _ hCastNeZero, add_sub_cancel_left, map_zero] at this
      exact (by positivity : (0 : ℤ) < 1 ^ 2 + (t j).2.1 ^ 2).ne' (by exact_mod_cast this)
    · simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, mul_div_cancel₀ _ hCastNeZero, gaussianCenter]
      linear_combination ((t j).2.1 : ℂ) ^ 2 * Complex.I_sq
  · choose t w k q e using fun j => exists_bounded_affine_representation (N := N) (mul_ne_zero hCastNeZero (m j).1) (by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (m j).2)
    refine ⟨T.equivFin ⟨t, Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨?_, k j⟩⟩, w, q, funext fun j => ?_⟩
    · have := (k j).box
      have := (k j).2.1
      simp only [mem_product, mem_Icc, mem_range]
      omega
    · simp only [Equiv.symm_apply_apply, e, mul_div_cancel_left₀ _ hCastNeZero]

end PureShimuraBounds2.HeightSizeComparisons.MonomialChartRefinement
