/- Reading edition
Proves that under a share-kernel bound over log-dense moduli, each component prime
Dirichlet series of a share system minus its simple pole at one extends holomorphically
into a half-plane past one.
-/

module

public import P.ZeroEstimates.S.SmoothedDeviationLipschitzAndIntegrability
public import P.ZeroEstimates.A.AnalyticContinuationOfWeightedPrimeSeries

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology NumberField


theorem exists_holomorphic_share_prime_series {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hAdmissible36 : isShareSystem sh) {𝒬 : Set ℕ} (hEtaPos11 : isLogDenseModuli 𝒬) {δ : ℝ} (hδ : 0 < δ) (hOneLePairDegree : δ ≤ 1 / 2)
    (h : shareKernelBound sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := exists_exp_integrable_smoothedDev hAdmissible36 hEtaPos11 hδ hOneLePairDegree h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := exists_holomorphic_ext_primeSeries (hAdmissible36.1 c) (hAdmissible36.apply_le_one2 c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end ZeroEstimates
