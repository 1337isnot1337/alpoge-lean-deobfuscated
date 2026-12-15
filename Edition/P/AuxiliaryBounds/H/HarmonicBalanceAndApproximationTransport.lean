/- Reading edition
Shows that harmonic balance persists under weaker exponents and matching scale parameters,
and transports combined approximation bounds across families with identical output maps.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem ScalingGridBounds.mono {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScalingGridBounds c' sc g) : ScalingGridBounds c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, hParamBound, hTPowLeBeta, hBetaLeLo, hScaleBound, hlo, hThin, hY⟩ := h
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT hcc
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
    nlinarith
  have hBetaTPowMono : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaT hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos hTPowLe), hτ⟩, hK, hParamBound, le_trans hTPowLe hTPowLeBeta, le_trans hBetaTPowMono hBetaLeLo,
    le_trans hBetaTPowMono hScaleBound, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := hThin P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos hTPowLe
  nlinarith

theorem ScalingGridBounds.congr_of_fields_eq {c : ℕ} {sc sc₁ : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScalingGridBounds c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    ScalingGridBounds c sc₁ g := by
  unfold ScalingGridBounds GridSizeBounds at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem CombinedApproxBound.nonneg2 (w : Setup2) {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.VanishingWeights sc (q α) (a α)} {R D ε : ℝ}
    (h : w.CombinedApproxBound J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (DegreeTheory.D_nonneg w.d hy.fin) hy.ht

theorem Setup2.VanishingWeights.exists_of_weights_eq (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    (h : a = b) : ∃ J' : w.VanishingWeights sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem CombinedApproxBound.congr_of_Y_eq (w : Setup2) {sc sc' : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.VanishingWeights sc (q α) (a α)}
    {J' : ∀ α, w.VanishingWeights sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.CombinedApproxBound J R D ε) :
    w.CombinedApproxBound J' R D ε := by
  intro X hX
  have e : w.combinedApproximant J' X = w.combinedApproximant J X := by
    simp only [Setup2.combinedApproximant, h]
  rw [e]
  exact hP X hX

end ZeroEstimates
