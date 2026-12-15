/- Reading edition
Uses maximal minor facts and evaluation bounds to show that weight forms admit a
normalized basis whose evaluation submatrix is the identity, with coefficients in the same
subfield.
-/

import P.SurfaceInequalities.F.FrameIndependenceAndGrowthParameters

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem matched_generated_of_point_bounds : MatchedGeneratedOfJetIndex := by
  intro isAscending polyOfCoeffs k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm hTransBasis
  obtain ⟨p1, p2, -⟩ := polyOfCoeffs k K X s b hb L w M Q r f hw hf hQ hm
  refine ⟨?_, fun σ f' h1 h2 => ?_⟩
  · obtain ⟨σ, hσ⟩ := (isAscending k _ r _).1.mp (p1 hTransBasis.1)
    refine ⟨σ, _, IsSectionBasis.mul hTransBasis (c := ((evaluationMatrix3 Q f).submatrix id σ)⁻¹) ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hσ
    · rw [(p2 r _).1]
      exact Matrix.nonsing_inv_mul _ hσ.isUnit
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hTransBasis.2 ▸ IsSectionBasis.mem_of_inputs h1 i)
    have h3 : evaluationMatrix3 Q f' = Matrix.of g * evaluationMatrix3 Q f := by
      rw [← (p2 r _).1]
      exact congrArg _ (funext fun i => (hg i).symm)
    have h4 : Matrix.of g * (evaluationMatrix3 Q f).submatrix id σ = 1 := by
      rw [← h2, h3]
      rfl
    have h5 := mul_eq_one_comm.mp h4
    have hDetNeZero := (Matrix.isUnit_det_of_left_inverse h4).ne_zero
    refine ⟨hDetNeZero, by rw [h3, ← Matrix.mul_assoc, h5, Matrix.one_mul], fun T hT i j => ?_⟩
    let A : Matrix (Fin r) (Fin r) T := .of fun i j => ⟨evaluationMatrix3 Q f i (σ j), hT _ _⟩
    have hA : T.subtype.mapMatrix A = (evaluationMatrix3 Q f).submatrix id σ := rfl
    have h7 : A.det ≠ 0 := fun h => hDetNeZero (by rw [← hA, ← RingHom.map_det, h, map_zero])
    have hOfEqInv : Matrix.of g = T.subtype.mapMatrix A⁻¹ := by
      rw [← mul_one (T.subtype.mapMatrix A⁻¹), ← h5, ← mul_assoc, ← hA, ← map_mul, Matrix.nonsing_inv_mul _ h7.isUnit,
        map_one, one_mul]
    rw [h3, hOfEqInv, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (A⁻¹ i l).2 (hT _ _)

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
