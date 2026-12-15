/- Reading edition
Proves homogeneous evaluation scales by c^e and deduces that model points and their
associated values are invariant under nonzero scalar rescaling of coordinates.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace infinite_depth_scaling

theorem aeval_smul_of_is_homogeneous8 {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have hSumD : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hSumD]
  ring

end infinite_depth_scaling

theorem infinite_depth_scaling : InfiniteDepthScaling := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, hEval, hr, hvProp⟩ => ?_⟩
  · rw [infinite_depth_scaling.aeval_smul_of_is_homogeneous8 G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [infinite_depth_scaling.aeval_smul_of_is_homogeneous8 H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) hEval
    · rw [infinite_depth_scaling.aeval_smul_of_is_homogeneous8 G e hG, infinite_depth_scaling.aeval_smul_of_is_homogeneous8 H e hH, hvProp,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end ArithmeticCore.imports
