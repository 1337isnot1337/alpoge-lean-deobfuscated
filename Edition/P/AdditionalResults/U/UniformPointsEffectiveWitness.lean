/- Reading edition
Uses an effective form hypothesis and an auxiliary construction to obtain a witness and
its associated bound for the uniform points conclusion.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.UniformPoints.C.ComputableUniformNondominatingCovers
set_option autoImplicit false

theorem UniformPoints2.ResidueReductionTransfer.uniform_witness_of_effective_form (hComputable14 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : UniformPoints2.cutoutGivesPeriodRepresentation := fun cmp hCmpArg μ hUniformLast => by
  obtain ⟨G, cG, h⟩ := UniformPoints2.ComputablePointCovers.uniform_nondominating_cover hComputable14 cmp hCmpArg hUniformLast
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X hNestedDeg => ?_⟩
  obtain ⟨𝒵, hZSpec, hZMem, hZBound⟩ := h k σ N l t ht K hK X hNestedDeg
  exact ⟨𝒵, hZSpec, hZMem, fun Z m => ⟨(hZBound Z m).1, (hZBound Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
