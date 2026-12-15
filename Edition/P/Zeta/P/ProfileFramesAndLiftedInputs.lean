/- Reading edition
Defines total profile mass, height scales, frames bundling modulus and scale constraints,
products of selected primes, local pairings, and lifted inputs with error outputs over
selected indices.
-/

module

public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.A.AdaptedPathIsometryProperty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

structure TowerSandwichBounds (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ) : Prop where
  width_params_exist : ScaleConditions2 c sc g
  logBound2 : 100 ≤ z
  valLeOne : z ≤ S
  hSPowLeT3 : S ^ c ≤ sc.T
  scaled_linear_term_le_fourth_pow : (sc.n : ℝ) ≤ z
  depthBound2 : sc.n * Real.log sc.Y ≤ z
  hKLe12 : (g.K : ℝ) ≤ S
  scaled_bound_le : Real.exp (g.K * g.η) ≤ 2
  etaLe : g.η ≤ (z ^ 3)⁻¹
  scaleCondition : (g.β * sc.T) ^ c ≤ sc.G

def totalProfileMass (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def heightScale5 (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.ZeroEstimates.RectangleRepresentation.weightedRectangleSum {g : ExtendedGridPoint} (s : RectangleRepresentation g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  alphaSizeBound : S ^ 20 ≤ N
  hNLeTwoTheta : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.IsBandConstant (a α)
  hYPowLeQ2 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  qCondition : ∀ α, Real.log (q α) ≤ z
  omegaDvdQ : ∀ α, Ω α ∣ q α
  qLower : ∀ α, sc.T ^ c * Ω α ≤ q α
  hQBound32 : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def primeProductOf {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : Setup2)

def _root_.ZeroEstimates.Setup2.localPairing2 (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).nu2 z)

variable {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.ZeroEstimates.Setup2.stackedOutput (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) : w.A.M.F :=
  w.combinedApproximant (fun k : σ × Fin N => J k.1) X

def _root_.ZeroEstimates.Setup2.residueQuotientPartitionSum (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) : w.A.M.F :=
  coneSum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def liftedInputs {σ : Type} [DecidableEq σ] {N : ℕ} {q q' degreeVec : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((degreeVec k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.ZeroEstimates.Setup2.errorOutput {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q degreeVec : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (degreeVec α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1)) : w.A.M.F :=
  coneSum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k))

end ZetaTheory
