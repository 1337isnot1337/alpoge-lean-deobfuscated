/- Reading edition
Combines definability, evaluation formulas and point enumeration to show that a suitable
basis of weight one forms exists and admits a base volume witness.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem exists_finite_level : RecursiveStepOfBranchEstimates := by
  intro hTendstoCoeff sp en hHeightBound hGaussVal K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (exists_section_bases_of_genus_ge_two sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en Qbar K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (hTendstoCoeff.trop Qbar ⊤).neg _ ((hTendstoCoeff.trop Qbar ⊤).log _
    (hTendstoCoeff.mat Qbar (Fin M) ⊤ _ (fun τ => (evaluationMatrix3 Q f).map τ.φ) _ (fun i j => (hTendstoCoeff.alg Qbar ⊤).atom _ trivial)
      ((hHeightBound Qbar ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (hTendstoCoeff.totals Unit (pure ()) Qbar (fun _ => RingHom.id Qbar) Empty Empty.elim
    (EventuallyRingHom2.of_ringHom _ (B := fun _ => Qbar) fun _ => RingHom.id Qbar)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, finsetHeight (RingHom.id Qbar) S - finsetHeight (RingHom.id Qbar) T, hf, fun E _ _ _ T' hTPrime => ?_⟩
  simp only [hGaussVal Qbar K X s b hb L 1 M Q g f one_pos hL hQ (IsSectionBasis.mem_of_inputs hf)]
  exact h1 E T' hTPrime

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
