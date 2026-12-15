/- Reading edition
Combines the explicit growth estimate with the bounded change of transcendence basis
construction to obtain the reverse height comparison criterion.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.H.HeightBoundsForBasisChange
set_option autoImplicit false
namespace UniformPoints2.HeightBasisChange.V
theorem reverse2 (hDegreeBound31 : UniformPoints2.degreeBoundFromValuations) : UniformPoints2.V.smallHeightChartExists := ⟨_, fun _ => rowSchedule rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, hRel, h⟩ hu ⟨_, hSame, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, hStepAux5, a, b⟩, e⟩ := exists_bounded_basis_change hDegreeBound31 n hz hs top hRel (valuation_mul_height_le_iff.1 h).1 ((valuation_mul_height_le_iff.1 h).2 0) hu hSame (valuation_mul_height_le_iff.1 h').1 (valuation_mul_height_le_iff.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, hStepAux5, valuation_mul_height_le_iff.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end UniformPoints2.HeightBasisChange.V
