/- Reading edition
Derives a row-scheduling property from a counting hypothesis. The proof uses that a simple
transcendental extension of a characteristic-zero field again has characteristic zero.
-/

import P.SurfaceInequalities.F.FrameAndSpecializationLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem row_schedule_of_counting : DerivationExistenceStep := by
  intro cl L Ω _ _ _ t hB
  have := hB.char
  have := hB.alg
  have : CharZero L⟮t⟯ := algebraRat.charZero _
  obtain ⟨A, h1, h2⟩ := cl.setupB L L⟮t⟯ (AdjoinSimple.gen L t)
    (fun h => hB.trans (by simpa using h.algebraMap (A := Ω)))
    (lift_injective _ (by rw [lift_adjoin_simple, IntermediateField.lift_top]; rfl)) 0 1
  obtain ⟨d, hd, -⟩ := cl.setupA L⟮t⟯ Ω A
  refine ⟨d, by simpa [h2] using hd (AdjoinSimple.gen L t), fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, h1]
  simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
