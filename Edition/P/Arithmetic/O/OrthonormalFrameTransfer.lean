/- Reading edition
Transfers an orthonormality statement between two normed spaces with matching frames,
unpacking each frame description and applying the given transfer hypothesis.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem orthonormal_transfer_of_frames : TensorUnitBallStep := by
  rintro hT k V V' _ _ _ _ _ b ν ν' _ _ ⟨r, e, rfl, h⟩ ⟨r', e', rfl, h'⟩
  obtain ⟨on, sp⟩ := hT k V V' b ν ν' r r' e e' h h'
  refine ⟨⟨_, _, sp, on⟩, fun s hs h1 => ?_, fun v hV v' hv' => ?_⟩
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.ge hs)
    refine sum_mem fun p _ => ?_
    rw [smul_tmul']
    exact tmul_mem_sums ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
      (norm_smul_frame_eq h _ _).trans_le ((valuation_coeff_le_norm_sum2 on a p).trans h1)⟩ ⟨Submodule.subset_span ⟨_, rfl⟩, (norm_frame_eq_one h' _).le⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hV
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv'
    have := on fun p => x (finProdFinEquiv.symm p).1 * x' (finProdFinEquiv.symm p).2
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => (x p.1 * x' p.2) • e p.1 ⊗ₜ[k] e' p.2,
      Fintype.sum_prod_type] at this
    simp only [← smul_tmul_smul, ← tmul_sum, ← sum_tmul] at this
    rw [this]
    exact Finset.sup_le fun p _ => by rw [map_mul]; exact mul_le_mul' (valuation_coeff_le_norm_sum2 h x _) (valuation_coeff_le_norm_sum2 h' x' _)

end ArithmeticCore.ValuedFunctionFields.riemannRoch
