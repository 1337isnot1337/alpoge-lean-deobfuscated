/- Reading edition
Defines a lower bound for counting bounded integral lifts of modular matrices and a
related weighted norm estimate for families of holomorphic functions.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def boundedLiftCount (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(T : ℤ)) T).filter
    fun M => (Matrix.of M).det = 1 ∧ (Matrix.of M).map (Int.cast : ℤ → ZMod p) = g).card

def BoundedLiftCountLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ZMod p)) (T : ℕ), p ^ 12 ≤ T → 2 ^ 800 ≤ T →
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      boundedLiftCount p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T

noncomputable def weightedNorm (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : ℝ := ‖F ζ‖ * ζ.im ^ k

noncomputable def normComparisonCenter : ℍ := ⟨3 / 2 * Complex.I, by simp⟩

noncomputable def normComparisonError (k T : ℝ) (M n : ℕ) : ℝ :=
  100 * Real.exp 4 * k * T ^ 2 * (2 * Real.log T + 5) / (M * n)

def WeightedNormProductBound : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (red : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) (k T : ℝ) (M : ℕ),
    (∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) → (∀ g, IsBoundedAtImInfty (F g)) → 0 ≤ k → 1 ≤ T →
    0 < M →
    (∀ g (γ : SL(2, ℤ)) z, weightedNorm k (F g) (γ • z) = weightedNorm k (F (g * red γ)) z) →
    (∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧ ∀ γ ∈ t, red γ = h ∧ ∀ i j, |(γ i j : ℝ)| ≤ T) →
    ∃ w ∈ Metric.ball normComparisonCenter (1 / 5), ∀ g (ζ : ℍ),
      weightedNorm k (F g) ζ ^ Fintype.card G ≤ (∏ g', weightedNorm k (F g') w) *
        Real.exp (Fintype.card G * (k * |Real.log ζ.im| + normComparisonError k T M (Fintype.card G)))

end ArithmeticResults
