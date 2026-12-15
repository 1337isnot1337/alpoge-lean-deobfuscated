/- Reading edition
Shows that certain infima of norms on two vector spaces with orthonormal frames are
attained, identifying the infimum with an explicit least element built from submodule
spans.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights
import P.Arithmetic.N.NormalizationReductionAndDualFunctionals

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem norm_infimum_eq_of_orthonormal : OrthonormalTensorStep := by
  intro k V V' _ _ _ _ _ b ν ν' r r' e e' h h'
  refine ⟨fun a => IsLeast.csInf_eq ⟨⟨_, a, _, fun p => ⟨_, ⟨Submodule.subset_span ⟨_, rfl⟩, (norm_frame_eq_one h _).le⟩, _,
    ⟨Submodule.subset_span ⟨_, rfl⟩, (norm_frame_eq_one h' _).le⟩, rfl⟩,
    fun p => Finset.le_sup (f := fun p => b (a p)) (Finset.mem_univ p), rfl⟩, ?_⟩, ?_⟩
  · rintro s ⟨n, c, q, hq, hc, hSMem⟩
    obtain ⟨g, g1, g2⟩ := exists_coord_functionals_of_linearIndependent (linearIndependent_of_isOrthonormal h)
    obtain ⟨g', hGOrtho, hGSpan⟩ := exists_coord_functionals_of_linearIndependent (linearIndependent_of_isOrthonormal h')
    refine Finset.sup_le fun p _ => ?_
    have := congrArg (LinearMap.mul' k k ∘ₗ map (g (finProdFinEquiv.symm p).1) (g' (finProdFinEquiv.symm p).2)) hSMem
    rw [map_sum, map_sum, Finset.sum_eq_single p (fun p' _ hp => by
      simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, g2, hGSpan, ite_zero_mul_ite_zero]
      rw [if_neg fun hh => hp (finProdFinEquiv.symm.injective (Prod.ext hh.1 hh.2)).symm, smul_zero]) (by simp)] at this
    simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, g2, hGSpan, if_true, smul_eq_mul,
      mul_one] at this
    rw [this]
    refine b.map_sum_le fun i _ => ?_
    obtain ⟨v, ⟨v1, v2⟩, v', ⟨v1', v2'⟩, hi⟩ := hq i
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 v1
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 v1'
    rw [← hi, map_tmul, LinearMap.mul'_apply, g1, hGOrtho, map_mul, map_mul]
    exact (mul_le_of_le_one_right' (mul_le_one' ((valuation_coeff_le_norm_sum2 h x _).trans v2) ((valuation_coeff_le_norm_sum2 h' x' _).trans v2'))).trans (hc i)
  · rw [box, Submodule.map₂_span_span]
    congr 1
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]; rfl⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
