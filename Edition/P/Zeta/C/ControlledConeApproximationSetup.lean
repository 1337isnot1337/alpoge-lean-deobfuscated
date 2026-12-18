/- Reading edition
Defines the cone point built from binomial matrices of residue data, the
controlled-approximation predicate for nondegenerate inputs, a prime-power modulus size
condition, and the standing profile hypotheses. Warning: UnitIntervalModel states no
unit interval. Its hypotheses bound β₀ by 1/100, require 1 ≤ h, and require 2h at most
each prime in the weighting.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.D.DepthProfileConstructionStatements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def binomialConePoint (w : Setup2 L) (P : Nat.Primes) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  w.toBase5.coneSum2 P n (fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => A ν.1.1 ν.1.2)
    fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) o => ProjectiveLineShells.binomialMatrix (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2

open Classical in
def ControlledApprox (w : Setup2 L) (ω : PrimeWeights2) (S : ℝ) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ} (q : ℕ) [NeZero q]
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : ∀ P : Nat.Primes, (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (R B e δ : ℝ) : Prop :=
  ∀ Z : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D q, Uniform2 (fun o (ν : κ × Fin (r + 1)) => Z ν o) →
    ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.conjugatesNearResidues P n (tau2 S) (E P) fun ν => w.galoisIntegerLift 1 (Z ν)) →
          HasWeightedReductionApproximation w ω y (fun P => binomialConePoint w P n A (s P) (E P)) e δ

def PrimePowersSmallRelativeToModulus (ω : PrimeWeights2) (S : ℝ) (n q : ℕ) : Prop := ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q

def UnitIntervalModel (ω : PrimeWeights2) (n k : ℕ) {N : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ) : Prop :=
  0 < h ∧ 0 < η ∧ 1 ≤ n ∧ k ≤ n ∧ (∀ t, isAdmissibleProfile β₀ η k (f t)) ∧ β₀ ≤ 1 / 100 ∧ 1 ≤ h ∧
    ∀ P ∈ ω.S, 2 * h ≤ ((P : ℕ) : ℝ)

end ZetaTheory.GridApproximation
