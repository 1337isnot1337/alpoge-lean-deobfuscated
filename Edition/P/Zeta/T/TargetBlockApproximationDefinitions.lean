/- Reading edition
Defines admissible step-index sets, exponentially weighted block sums, profile sums,
weighted expansions of localized step atoms, and piecewise-constant bin averages of the
target function on uniform Δ-intervals. Name to read with care: `component2` is the
component group element map, with a meaningless suffix.
-/

module

public import P.Zeta.P.PrimeShiftCorrelationEstimates
public import P.Zeta.L.LogDerivativePairingDefinitions

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def blockIndices (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def dampedBlockSum (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ blockIndices η β a Δ, Real.exp ((s : ℝ) * η / 2) * shiftedStepFunction η ψ s u

noncomputable def profileSum (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def stepExpansion {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (component2 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with component2 i = τ, ∑ s ∈ S i,
    w i s * shiftedStepFunction η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def stepAtom (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (atomGroup : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if atomGroup = τ then shiftedStepFunction η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def targetBinAvg (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end ZetaTheory.TargetApprox
