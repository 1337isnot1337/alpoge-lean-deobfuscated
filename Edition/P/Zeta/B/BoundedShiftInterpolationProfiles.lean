/- Reading edition
Defines bounded shifts, weighted indicator tables, three-point interpolation, shifted
profile suprema, and a binomially weighted extraction of coordinates.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

structure AdmissibleBandProfile (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  hSupport28 : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  intervalSubset : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ admissibleWindow p

def indicator2 (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def weightedIndicatorTable {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : ProfileFamily m := fun i => c i • indicator2 f

def threePoints (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {IntegralProjectivePoint.weightLevelSet p (some (-1)), IntegralProjectivePoint.weightLevelSet p (some (-2)), IntegralProjectivePoint.weightLevelSet p none}

def threePointFun (S : Scheme2 D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : ProfileFamily q) (Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = IntegralProjectivePoint.weightLevelSet p none then nodeShellPoint S n t₃ Z none
    else if v = IntegralProjectivePoint.weightLevelSet p (some (-2)) then nodeShellPoint S n t₂ Z (some (-2)) else nodeShellPoint S n t₁ Z (some (-1))

def normalizedThreePointFibreInterp (S : Scheme2 D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : SampleDomain → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • fibreInterp p (threePoints p)
    (threePointFun S n (ϖ • weightedIndicatorTable (fun i => 3 * (m - i)) f) (ϖ • weightedIndicatorTable (fun i => 3 * (m - i)) f)
      (ϖ • weightedIndicatorTable (fun i => 4 * (m - i + k)) f) Z) (IntegralProjectivePoint.weightLevelSet p (some 0))

def totalDegreeCutoffMonomialTable (r m k : ℕ) (f : ℝ → ℕ) : ProfileFamily m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def columnCutoffMonomialTable (r : ℕ) (f : ℝ → ℕ) : ProfileFamily r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def shiftMonomialRows (r k : ℕ) {m : ℕ} (a : ProfileFamily m) : ProfileFamily r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def shiftedProfileSup (r k : ℕ) (f : ℝ → ℕ) : ProfileFamily r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => shiftMonomialRows r k' (totalDegreeCutoffMonomialTable r (r - k') k' f) i j μ

def sub2 (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end ZetaTheory.IsSaturated2
