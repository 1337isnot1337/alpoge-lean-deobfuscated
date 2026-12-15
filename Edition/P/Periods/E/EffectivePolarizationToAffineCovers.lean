/- Reading edition
Combines the existence of period frames with effective equivariant polarization to
construct affine pair covers with computably bounded factorial exponents.
-/

import P.Periods.G.GaloisCompatiblePeriodRepresentations

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem padded_refines_of_polarization {β : ℕ → ℕ} (frames : AdelicRepresentationExists) (h : EffectiveEquivariantPolarization β) : UniformTorsionCoverBound β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.exists_period_representation4 hχ hE (Nat.factorial_ne_zero _) inv

end PeriodLatticeRealization
