/- Reading edition
Combines vector formula identities, subspace bounds and characteristic zero of a saturated
lift to prove the target statement about rational data for a family.
-/

import P.Arithmetic.C.CommutatorSplitOfNodeDerivations

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem rational_lift_assembly : ReducedTraceStep := by
  intro cl co la hBase hLift sg L ι _ S f π D z N hD hp
  have := (S.saturated_of_lift_base S.pos.some).charZero3
  let α : (∀ i, S.K i) → S.ComponentPlace → ℤ → L := fun g β i => β.2.laurentCoeff (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(cubicAlternatingPairing (α 1) (α (x * f)) + cubicAlternatingPairing (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := hLift L S n z fun β => (hp β).1
  choose T hT liftElem2 using hT
  obtain ⟨Γ, hGamma⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := hBase L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ hGamma (liftElem2 f) (liftElem2 1) (liftElem2 x) (liftElem2 (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, reducedLieAction] using LinearApproximation.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [IsReducedTraceValue, IsTraceDecomposition, hY, hT, linearParameterCoeff])
  simp only [linearParameterCoeff]
  push_cast at this ⊢
  linear_combination this / 6

end ArithmeticCore.ValuedFunctionFields.Conjugation
