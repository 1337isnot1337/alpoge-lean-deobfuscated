/- Reading edition
Establishes the stated height criterion for monic polynomials of bounded degree over field
extensions, first transferring characteristic zero to the extension.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.B.BoundedPolynomialsAndCriticalValues
set_option autoImplicit false

namespace UniformPoints2.CriticalValueBounds.W

theorem imported_height_bound_criterion2 : UniformPoints2.W.MonicResolventBound := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, hIterTwoPow, hIterAckFive, hIterAckSix, a7⟩ := exists_bounded_critical_fibers d Δ m e
  refine ⟨f, S, N, a1, a2, a3, hIterTwoPow, hIterAckFive, hIterAckSix, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end UniformPoints2.CriticalValueBounds.W
