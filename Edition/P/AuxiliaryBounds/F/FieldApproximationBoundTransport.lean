/- Reading edition
Establishes monotonicity and transport of field scaling conditions, preserves approximant
maps under equal weights and derives nonnegativity of the combined degree bound.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Setup2

theorem HasBalancedWitness.mono (w : Setup2 L) {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : w.HasBalancedWitness c' sc g) :
    w.HasBalancedWitness c sc g := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  exact ⟨ZeroEstimates.ScalingGridBounds.mono hcc h.1, HasWitnessAtScale.mono_exponent w h.2 hOneLeT hcc⟩

theorem HasBalancedWitness.congr_of_fields_eq (w : Setup2 L) {c : ℕ} {sc sc₁ : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : w.HasBalancedWitness c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.HasBalancedWitness c sc₁ g := by
  unfold Setup2.HasBalancedWitness Setup2.HasWitnessAtScale ScalingGridBounds GridSizeBounds at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem VanishingWeights.exists_of_weights_eq (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) (h : a = b) : ∃ J' : w.VanishingWeights sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end Setup2

theorem CombinedApproxBound.nonneg2 (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.VanishingWeights sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.CombinedApproxBound J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy (∀ α, ResidueVector w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.height_nonneg30 _ hy.fin) hy.ht

theorem CombinedApproxBound.congr_of_Y_eq (w : Setup2 L) {sc sc' : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.VanishingWeights sc β (q α) (a α)}
    {J' : ∀ α, w.VanishingWeights sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.CombinedApproxBound J R D ε) :
    w.CombinedApproxBound J' R D ε := by
  intro X hX
  have e : w.combinedApproximant J' X = w.combinedApproximant J X := by
    simp only [Setup2.combinedApproximant, h]
  rw [e]
  exact hP X hX

end ZeroEstimates.Field.Quantitative2
