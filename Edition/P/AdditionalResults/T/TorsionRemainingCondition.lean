/- Reading edition
Extends an embedding of the number field to its algebraic closure, realizes a period
lattice, and obtains a period matrix compatible with the given complex structure.
-/

import P.AdditionalResults.U.UniformizationPairingFromFrames
import P.Periods.N.NormalizedExponentialExistence

set_option autoImplicit false

theorem TorsionPoints2.P.remaining_condition : TorsionPoints2.EmbeddingAndPeriodMatrixExistence := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K NumberFieldHeights4.Algebraic2 :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : NumberFieldHeights4.Algebraic2 →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := PeriodLatticeRealization.exists_normalized_exponential (TorsionPoints2.mollify A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := TorsionPoints2.P.PairingCompatibility.exists_compatible_lattice_period_matrix F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
