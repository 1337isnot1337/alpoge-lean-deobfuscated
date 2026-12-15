/- Reading edition
Shows that the final degree and height bound function is computable from computable inputs
and is dominated by a threefold iterate of any admissible growth function bounding the
inputs.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.S.ScaledHeightBoundJumpEstimate
import P.Periods.S.ScaledHeightBoundComputability

namespace PeriodLatticeRealization.ConcreteEstimates

open PeriodLatticeRealization.Closed2

theorem transcendenceBasisAlgSize_holds : TranscendenceBasisAlgSize := fun e C => ⟨TranscendenceBasisAlgSize.computable_scaled_final_bound, fun G hG he hC g d => by
  have : BoundedBy (jump2 G) C := ⟨fun n d => (hC n d).trans (hG.le_jump _)⟩
  have : BoundedEstimate (jump2 G) e := @BoundedBy.bound _ e ⟨he⟩ hG
  have key := TranscendenceBasisAlgSize.scaled_final_bound_le_jump (E := e) (C := C) hG.jump2 g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.jump2.jump2.le_jump _)⟩

end PeriodLatticeRealization.ConcreteEstimates
