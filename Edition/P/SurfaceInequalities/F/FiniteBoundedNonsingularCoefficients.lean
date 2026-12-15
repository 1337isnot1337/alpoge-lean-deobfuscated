/- Reading edition
Shows the set of bounded coefficient data with nonzero determinant is finite, then uses a
finite parametrisation of that set to produce the required parameter family.
-/

import P.SurfaceInequalities.F.FrameAndSpecializationLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem bounded_coeffs_det_ne_zero_finite (cl : FunctionFieldInputs) (or : FrameOrderProperties) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : GoodReductionData X b) (L : ℕ) : (progressionPlaces X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.valMul k K y _ h1⟩

theorem exists_finite_coeff_parametrisation : PointEnumerationStep := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (bounded_coeffs_det_ne_zero_finite cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
