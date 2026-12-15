/- Reading edition
Assuming band approximants exist, shows that lifted inputs satisfy, at each chosen prime,
a local pairing lower bound against the stacked output up to a small mass-dependent error.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.C.CarryControlForLiftedInputs
public import P.Zeta.F.FramePrimePairingLowerBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem liftedInputs_localPairing_lower_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (ch : Finset σ) (q' degreeVec : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (degreeVec α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
      (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)), Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.localPairing2 (Q j) (w.stackedOutput N J (liftedInputs ch X₁ E X'))
          (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω (Q j) (A j) (liftedInputs ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.localPairing2 (Q j) (w.stackedOutput N J (liftedInputs ch X₁ E X'))
        ((heightScale5 sc g).toNNReal • w.errorOutput ch X₁ E) := by
  obtain ⟨c1, h1⟩ := exists_lifted_pairing_lower_bound hH
  obtain ⟨c2, h2⟩ := frame_prime_pairing_lower_bound hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' degreeVec _ _ m Q A hQ hQAux hA hNatCast hCastAux X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' degreeVec m Q A hQ hQAux hA
    hNatCast hCastAux X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' degreeVec m Q A hQ hQAux hA
    hNatCast hCastAux X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end ZetaTheory
