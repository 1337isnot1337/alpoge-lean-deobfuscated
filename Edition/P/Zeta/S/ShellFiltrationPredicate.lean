/- Reading edition
Defines a predicate on a projective filtration asserting finite degree, stabilizer
invariance, sign conditions on pairings, an exact norm identity and lower bounds on local
pairings against shell points.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

def IntegralProjectivePoint.point2 (p : ℕ) [Fact p.Prime] (v : IntegralProjectivePoint) : OnePoint (PrimeFieldClosure p) := embed2 (K := PrimeFieldClosure p) p (IntegralProjectivePoint.weightLevelSet p v)

structure IsShellFiltration (n : ℕ) (U : Set ℝ) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : FrobeniusProjectiveFiltration p W.M) : Prop where
  hasFiniteDegree : η.HasFiniteDegree2
  fix : ∀ s, Invariant2 Z (η.eval2 s)
  pos : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η
  neg : ∀ B : SignedDigitExpansion, -hCellDim p n (windowProfileFamily2 c U) ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) η
  norm_sq_eq_weighted_step_sum : norm2 η ^ 2 = tableGram p n (windowProfileFamily2 c U) (windowProfileFamily2 c U)
  con : ∀ y, IsTruncatedAntitone n y → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
    tableGram p n (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v₀)) (finiteShellPoint S n (windowProfileFamily2 y U) Z v₀) η
  fib : isGapBounded p (indicatorWeight U) (windowProfileFamily2 c U) → η.eval2 (IntegralProjectivePoint.point2 p (some v₀)) = finiteShellPoint S n (windowProfileFamily2 c U) Z v₀
  dg : isModuliDominated p (windowProfileFamily2 c U) → η.degree4 ≤ rhoWeightedEnergy p n (windowProfileFamily2 c U)
  contract3 : isModuliDominated p (windowProfileFamily2 c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * tableGram p n (descendingProfileFamily r n (indicatorWeight U)) (windowProfileFamily2 c U) ≤ ProjectiveFiltration.localPairing OnePoint.infty (x • infinityShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z) η
  hLocalRelation : isModuliDominated p (windowProfileFamily2 c U) → ∀ y, IsTruncatedAntitone n y → isModuliDominated p (windowProfileFamily2 y U) → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
    tableGram p n (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤ ProjectiveFiltration.localPairing OnePoint.infty (infinityShellPoint S n (windowProfileFamily2 y U) Z) η
  gen : isModuliDominated p (windowProfileFamily2 c U) → ∀ y, IsTruncatedAntitone n y → isModuliDominated p (windowProfileFamily2 y U) → ∀ v : IntegralProjectivePoint,
    pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (windowProfileFamily2 y U) Z v)) η = tableGramRev p n (windowProfileFamily2 y U) (windowProfileFamily2 c U)
  hFiberEq : isInterlaced p (windowProfileFamily2 c U) → ∀ v : IntegralProjectivePoint, η.eval2 (IntegralProjectivePoint.point2 p v) = nodeShellPoint S n (windowProfileFamily2 c U) Z v
  hConjCompat : isInterlaced p (windowProfileFamily2 c U) → ∀ (v : ℤ) y, IsTruncatedAntitone n y → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
    tableGram p n (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (finiteShellPoint S n (windowProfileFamily2 y U) Z v) η

end ZetaTheory.ProjectiveLineShells
