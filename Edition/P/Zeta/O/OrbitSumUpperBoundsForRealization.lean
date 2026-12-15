/- Reading edition
Proves that for sufficiently large parameters, shifted orbit sums of realization step
functions along powers of the local automorphism are bounded by half the envelope
threshold and by n at the distinguished prime.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.W.WindowCountingAndOrbitSumBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shifted_orbit_sum_le_eventually :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      (∀ (p : R.supp) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
          R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (Support2.exponentBound : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
          R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ Support2.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro Support2 R hx
  exact ⟨fun p b τ u => Local5.orbit_sum_le_half_bound R hx p b τ u,
    fun p hp b τ u => Local5.orbit_sum_le_n_at_q0 R hx p hp b τ u⟩

end ZetaTheory.RegimeChecks
