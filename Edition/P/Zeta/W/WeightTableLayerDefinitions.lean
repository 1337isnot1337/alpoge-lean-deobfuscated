/- Reading edition
Defines box closure of a set, support of weight tables, layer data with monotone profiles,
the high, odd-resonance and remainder weight tables, and the interpolated layer vector
with its error budget.
-/

module
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.F.FiniteFibreBoxInterpolation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

inductive BoxClosure (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → BoxClosure G x
  | box {x y : W.M.F} : BoxClosure G x → BoxClosure G y → BoxClosure G (x ⊞₂ y)

def supportedIn {r : ℕ} (I : Set ℝ) (t : ProfileFamily r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def supportedValues {r : ℕ} (S : Scheme2 D) (n : ℕ) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : ProfileFamily r) (u : IntegralProjectivePoint), IsDecreasingTable n t ∧ supportedIn I t ∧ x = nodeShellPoint S n t Z u}

structure LayerData (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  weightDepth : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  twoLeLo : 2 ≤ lo
  threeALePLo : 3 * (a : ℝ) ≤ p * lo
  rankLeN : weightDepth ≤ n
  bBounded : ZeroEstimates.IsDecreasingProfile weightDepth b
  cBounded : ZeroEstimates.IsDecreasingProfile weightDepth c
  bLeOne : ∀ j μ, b j μ ≤ 1
  bSupport : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ admissibleWindow p
  cSupport : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ admissibleWindow p
  bAddNextCLe : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def highRange (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def scaledTentWeight (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def highWeightTable (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j =>
  (highRange a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + scaledTentWeight a b j μ * rho2 r i).toNNReal

def nearMultipleSet (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ highRange a) ∩ {μ | |a - e * μ| < μ / 3}

def multipleTentWeight (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def oddResonanceTable (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (weightDepth : ℕ) (B : Set ℝ) (e : ℕ) : ProfileFamily r := fun i j =>
  (nearMultipleSet a B e).indicator fun μ =>
    if j < weightDepth then (3 * a * ((c j μ : ℝ) + r / 2) + multipleTentWeight a e μ * rho2 r i).toNNReal else 0

def oddMultiples (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def remainderRange (a lo : ℝ) (B : Set ℝ) : Set ℝ := (highRange a ∪ ⋃ e ∈ oddMultiples a lo, nearMultipleSet a B e)ᶜ

def remainderTable (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : ProfileFamily r := fun _ j =>
  (remainderRange a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def isIndicatorOn {n : ℕ} (L : LayerData p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ highRange L.a → L.b j μ = if j < L.weightDepth ∧ μ ∈ B then 1 else 0

def interpolatedLayer (S : Scheme2 D) {n : ℕ} (L : LayerData p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (y : OnePoint (ZMod p) → W.M.F) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n))
    (s : IntegralProjectivePoint) : W.M.F :=
  fibreInterp p N (fun v => nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.weightLevelSet p)

def logPrimeErrorBound (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end ZetaTheory.LayerDecomposition
