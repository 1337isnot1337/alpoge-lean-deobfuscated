/- Reading edition
Identifies the weighted sum of shifted step profiles indexed by G × Fin R with the global
scale factor times the exponentially rescaled assembled block approximation.
-/

module

public import P.Zeta.B.BinApproximantConstruction
public import P.Zeta.V.VariationAndScalingLemmas

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem weightedStepSum_eq_scaled_assembled {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (hEtaLeBeta : η ≤ β) (hBetaLe13 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    stepExpansion η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => binScale ε T Δ i.2) (fun i : G × Fin R => blockIndices η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => binCoeff φ η β ε T Δ γ ψ i.1 i.2 * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => approxScaleConst ε T Δ c1 * expHalfTwist (binApproximant φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold blockIndices at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine natFloor_eq_on_inv_interval (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc stepExpansion η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => binScale ε T Δ i.2) (fun i : G × Fin R => blockIndices η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => binCoeff φ η β ε T Δ γ ψ i.1 i.2 * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ blockIndices η β (((r : ℕ) : ℝ) * Δ) Δ,
          binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            shiftedStepFunction η (φ τ ⌊(s : ℝ) * η⌋₊ (binScale ε T Δ r)) s u := by
        unfold stepExpansion
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ,
          binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            shiftedStepFunction η (φ τ ⌊(s : ℝ) * η⌋₊ (binScale ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ blockIndices η β ((r : ℝ) * Δ) Δ,
          binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            shiftedStepFunction η (φ τ ⌊(s : ℝ) * η⌋₊ (binScale ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, approxScaleConst ε T Δ c1 * (Real.exp (u / 2) *
          (binCoeff φ η β ε T Δ γ ψ τ r * binBlockFn φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold binBlockFn dampedBlockSum binProfile
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = binCoeff φ η β ε T Δ γ ψ τ r * approxScaleConst ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              shiftedStepFunction η (φ τ ⌊(r : ℝ) * Δ⌋₊ (binScale ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = approxScaleConst ε T Δ c1 * expHalfTwist (binApproximant φ η β ε T Δ γ ψ R) τ u := by
        unfold expHalfTwist binApproximant
        rw [Finset.mul_sum, Finset.mul_sum]

end ZetaTheory.TargetApprox
