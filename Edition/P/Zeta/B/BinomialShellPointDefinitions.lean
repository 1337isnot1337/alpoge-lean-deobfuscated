/- Reading edition
Defines the Pascal shift matrix, shell points at finite and infinite nodes built from cone
constructions, monotonicity and interlacing predicates on tables, and associated gram,
mass and weighted energy quantities.
-/

module
public import P.ZeroEstimates.P.ProjectiveFiltrationProfilesAndDiscrepancy
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

abbrev ProfileFamily (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def pascalShiftMatrix {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def binomialMatrix {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (pascalShiftMatrix r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def finiteShellPoint {r : ℕ} (S : Scheme2 D) (n : ℕ) (a : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  ZeroEstimates.Cone.coneSum2 S n a fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω)

def infinityShellPoint {r : ℕ} (S : Scheme2 D) (n : ℕ) (a : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) Z

abbrev IntegralProjectivePoint : Type := Option ℤ

def IntegralProjectivePoint.weightLevelSet (p : ℕ) : IntegralProjectivePoint → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def nodeShellPoint {r : ℕ} (S : Scheme2 D) (n : ℕ) (a : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) : IntegralProjectivePoint → W.M.F
  | none => infinityShellPoint S n a Z
  | some v => finiteShellPoint S n a Z v

def IsDecreasingTable {r : ℕ} (n : ℕ) (a : ProfileFamily r) : Prop := ∀ i, ZeroEstimates.IsDecreasingProfile n (a i)

def isModuliDominated (p : ℕ) {r : ℕ} (a : ProfileFamily r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ admissibleWindow p, a i.succ j μ ≤ a i.castSucc j μ

def isRowIncreasing (p : ℕ) {r : ℕ} (a : ProfileFamily r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ admissibleWindow p, a i.castSucc j μ ≤ a i.succ j μ

def isInterlaced (p : ℕ) {r : ℕ} (a : ProfileFamily r) : Prop :=
  isModuliDominated p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ admissibleWindow p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def isGapBounded (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : ProfileFamily r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ admissibleWindow p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def tableGram (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : ProfileFamily r) : ℝ := ∑ i, ZeroEstimates.Cone.blockMinGram p n (a i) (b i)

def tableGramRev (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : ProfileFamily r) : ℝ := tableGram p n a (b ∘ Fin.rev)

def hCellDim (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : ProfileFamily r) : ℝ := ∑ i, ZeroEstimates.Cone.mass2 p n (a i)

def rho2 (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def rhoWeightedEnergy (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : ProfileFamily r) : ℝ :=
  2 * ∑ i, rho2 r i * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (a i j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal)

def descendingProfileFamily (r n : ℕ) (γ : ℝ → ℝ≥0) : ProfileFamily r := fun i => (r - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile n γ

def constantProfileFamily (r n : ℕ) (γ : ℝ → ℝ≥0) : ProfileFamily r := fun _ => r • ZeroEstimates.Cone.prefixProfile n γ

def IsTruncatedAntitone {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def windowProfileFamily2 {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : ProfileFamily r := fun i j => c i j • AuxiliaryTheory.CoordinateModels.indicatorWeight U

def shiftIncrement {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end ZetaTheory.ProjectiveLineShells
