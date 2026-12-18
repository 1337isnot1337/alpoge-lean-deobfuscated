/- Reading edition
Defines weighted chains, prime transfer conditions, frames with controlled renamings, and
filtration representatives whose selected steps determine stage subobjects and their
residue approximations.
-/

import P.ExplicitBounds.S.ScaleParametersAndRepresentationAxioms
import P.Auxiliary.S.SingleLevelElementsAndShearBounds
import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.ExplicitBounds.S.SymmetrizationLawStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex PairedCoordinateIndex)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure DepthWeightBounds (K : ScaleParameters d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depBounds : ∀ l, 0 < dep l ∧ dep l ≤ n
  tauLeOne : ∀ l, τ l ≤ 1
  cardLe : Fintype.card (WittCoordinateIndex dep) ≤ K.Q

def depthWeight {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section CoordinateScales
variable (K : ScaleParameters d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev ChainPosition : Type := WittCoordinateIndex dep × Fin (K.Q ^ 13 + 1)

abbrev ExtendedFrameIndex : Type := ChainPosition K dep ⊕ PairedCoordinateIndex dep

def chainLength2 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def chainIndex (β : WittCoordinateIndex dep) : ℕ → ExtendedFrameIndex K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def extendedFrameSize : ExtendedFrameIndex K dep → ℝ
  | .inl x => K.chainStart + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.chainSpacing
  | .inr (_, false) => K.chainStart
  | .inr (_, true) => K.scaleSq

def chainWeight (x : ChainPosition K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ chainLength2 K τ (G.WittCoordinateIndex.slot x.1.1) then
    depthWeight (G.WittCoordinateIndex.digitDepth x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def baseWeight2 : ExtendedFrameIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => chainWeight K dep τ (x, j)
  | (.inr _, _) => 0

def stepWeight : ExtendedFrameIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => chainWeight K dep τ (x, j)
  | (.inr (β, false), j) => depthWeight (G.WittCoordinateIndex.digitDepth β) 0 j
  | (.inr (_, true), _) => 0

def endpointIndex : PairedCoordinateIndex dep → ExtendedFrameIndex K dep
  | (β, false) => chainIndex K dep β (chainLength2 K τ (G.WittCoordinateIndex.slot β))
  | (β, true) => .inr (β, true)

def matchedEndpointWeight (ω : ι → ℝ≥0) : PairedCoordinateIndex dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.WittCoordinateIndex.slot β) = τ (G.WittCoordinateIndex.slot β) then depthWeight (G.WittCoordinateIndex.digitDepth β) (chainLength2 K τ (G.WittCoordinateIndex.slot β)) j
    else 0
  | ((_, false), _) => 0

def extendedMatchedWeight (ω : ι → ℝ≥0) : ExtendedFrameIndex K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => matchedEndpointWeight K dep τ ω (x, j)

def chainPrefixTransform (u : ℤ) (v : ExtendedFrameIndex K dep → ℤ) : ExtendedFrameIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ chainLength2 K τ (G.WittCoordinateIndex.slot x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (chainIndex K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def endpointShear (z : ι → ℤ) : (ExtendedFrameIndex K dep → ℤ) → ExtendedFrameIndex K dep → ℤ :=
  coordinateShear (fun β : WittCoordinateIndex dep => endpointIndex K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.WittCoordinateIndex.slot β)

def initialShear (y : ι → ℤ) : (ExtendedFrameIndex K dep → ℤ) → ExtendedFrameIndex K dep → ℤ :=
  coordinateShear (fun β : WittCoordinateIndex dep => (Sum.inr (β, false) : ExtendedFrameIndex K dep)) (fun β => .inr (β, true))
    fun β => y (G.WittCoordinateIndex.slot β)

structure ChainFrame where
  I : Finset CoordSlot
  I' : Finset CoordSlot
  Z : ExtendedFrameIndex K dep → IntRandomVariable
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  hDisjoint7 : Disjoint I I'
  leftDepends : ∀ x, DependsOn (Z (.inl x)) (I : Set CoordSlot)
  rightDepends : ∀ x, DependsOn (Z (.inr x)) (I' : Set CoordSlot)
  hCoordFamily : ApproxProductUniform Z (extendedFrameSize K dep) 0
  approxUniform : ApproxProductUniform (Z ∘ endpointIndex K dep τ) (extendedFrameSize K dep ∘ endpointIndex K dep τ) 0
  leftRepresents : K.representsWeights (Z ∘ Sum.inl) (chainWeight K dep τ) y₀ (K.levelLambdaDivPow 60) 100 1
  baseRepresents : K.representsWeights Z (baseWeight2 K dep τ) y₀ (K.levelLambdaDivPow 60) 100 1
  stepRepresents : K.smallFiltration yp ∧ K.representsWeights Z (stepWeight K dep τ) yp (K.levelLambdaDivPow 60) 100 1
  extRepresents : ∀ ω, K.representsWeights (Z ∘ endpointIndex K dep τ) (matchedEndpointWeight K dep τ ω) (Θ ω) (K.levelLambdaDivPow 60) 100 1
  extendRepresents : ∀ ω, K.representsWeights Z (extendedMatchedWeight K dep τ ω) (Θ ω) (K.levelLambdaDivPow 60) 100 1

variable {K dep τ}

def ChainFrame.endpointFrame (R : ChainFrame K dep τ) : PairedCoordinateIndex dep → IntRandomVariable := R.Z ∘ endpointIndex K dep τ

def ChainFrame.scaledBasePoint (R : ChainFrame K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).centeredLift ((m : ℝ≥0) • R.y₀)

def ChainFrame.weightedPoint (R : ChainFrame K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).centeredLift ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure PrimeStepConditions (R : ChainFrame K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.candidatePrimes
  pos : 0 < m
  lo : K.chainSpacing - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.chainSpacing - K.scaleSq
  step : ∀ (β : WittCoordinateIndex dep) (i : ℕ), i + 1 ≤ chainLength2 K τ (G.WittCoordinateIndex.slot β) →
    realizesMove (A := A) (q := q) R.Z ((A.pl q).centeredLift ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (chainIndex K dep β (i + 1))
        (v (chainIndex K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (chainIndex K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.levelLambdaDivPow 59)

def ChainFrame.hasSmallPairing (R : ChainFrame K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.localBoxDefect q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def ChainFrame.hasTransferMove (R : ChainFrame K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  realizesMove R.Z (R.scaledBasePoint q m) (chainPrefixTransform K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.lambdaScale))

end CoordinateScales

section Laws
variable (K : ScaleParameters d n) {dep : ι → ℕ} (q : Nat.Primes) (exponents2 : ι → ℕ) (Λ : A.X q)
  (F : PairedCoordinateIndex dep → IntRandomVariable)

def withinShiftBounds (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ exponents2 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def isSmallPrimeMultiple (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ exponents2 l

def hasBoundedOriginDistance : Prop := Real.log (q : ℕ) * dist Λ IntegrableChain.o ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J

def hasUpperDefectBound : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.testFiltration y → 0 ≤ e →
    Symmetrization.NearFixedOfApprox K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -LocalDegreeBounds.adjustedFiltrationDegree d q Λ y ≤ K.levelLambdaDivPow 10 * K.J * norm2 y.centerByFirstMoment + (K.Q : ℝ) ^ 11 *
        K.lambdaScale * K.J * e +
      K.levelLambdaDivPow 40 * K.J

def hasWeightedLowerBound (offsets : PairedCoordinateIndex dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : WittCoordinateIndex dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.representsWeights F ((N : ℝ≥0) • G.wt dep s t) y (N * K.levelLambdaDivPow 50) 10 (K.Q ^ 10) →
    N * (K.weightedMass offsets (G.wt dep s t) - K.levelLambdaDivPow 9 * K.lambdaScale * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def hasSmallShiftMoves : Prop :=
  ∀ z, isSmallPrimeMultiple K q exponents2 z → ∃ h : finiteRenamingGroup,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.levelLambdaDivPow 10 * K.J ∧ FamilyDisagreementBound (renameFamily h F) (G.shearCoordinates dep z
        F) K.π

def supportsWeight (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.representsWeights F (G.wt dep 0 fun β => ω (G.WittCoordinateIndex.slot β)) x (K.levelLambdaDivPow 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm2 x.centerByFirstMoment + K.levelLambdaDivPow 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * pairing2 v.centerByFirstMoment x.centerByFirstMoment - K.levelLambdaDivPow 10 * K.J * norm2 v.centerByFirstMoment ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure PrimeFrame (K : ScaleParameters d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : PairedCoordinateIndex dep → IntRandomVariable
  offset7 : PairedCoordinateIndex dep → ℝ
  exponent2 : ι → ℕ
  move : (ι → ℤ) → finiteRenamingGroup
  mem : q ∈ K.level.candidatePrimes
  volume3 : (A.pl q).relativeVolume Λ = 0
  hCoordFamily : ApproxProductUniform frame offset7 0
  size : ∀ α, offset7 α ∈ K.level.sizes ∧ K.scaleSq ≤ offset7 α
  offsetGap : ∀ β, offset7 (β, true) + K.scaleSq ≤ offset7 (β, false)
  tauBound : ∀ l, τ l * K.J ≤ exponent2 l * Real.log (q : ℕ) ∧
    exponent2 l * Real.log (q : ℕ) ≤ 2 * K.J
  move_zero : move 0 = 1
  move_agreeOff_digit_image : ∀ z, withinShiftBounds K q exponent2 z →
    FamilyDisagreementBound (renameFamily (move z) frame) (G.shearCoordinates dep z frame) K.π
  distBound2 : hasBoundedOriginDistance K q Λ
  top : hasUpperDefectBound K q Λ frame
  weightedLowerBound : hasWeightedLowerBound K q Λ frame offset7
  small : hasSmallShiftMoves K q exponent2 Λ frame

def shearAndScaleResidues {dep : ι → ℕ} {N : ℕ} (q : ℕ) (exponents2 : ι → ℕ) (z : ι → ℤ)
    (E : PairedCoordinateIndex dep → SampleDomain → ZMod N) : PairedCoordinateIndex dep → SampleDomain → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.WittCoordinateIndex.slot β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ exponents2 (G.WittCoordinateIndex.slot β) * E (β, true) ω

abbrev ResidueSubobjectFamily (A : ArithmeticModel) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → SampleDomain → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def admissibleWeights {dep : ι → ℕ} (s t : WittCoordinateIndex dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace PrimeFrame
variable {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeFrame K dep τ)

abbrev IsBounded2 (z : ι → ℤ) : Prop := withinShiftBounds K a.q a.exponent2 z

def hasStableSupportingPoint (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).relativeVolume p = 0 ∧ supportsWeight K a.q a.Λ a.frame ω p ∧
    ∀ z, a.IsBounded2 z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.levelLambdaDivPow 10 * K.J

def admissibleStage (x : G.StageDatum dep (ι → ℤ)) : Prop := a.IsBounded2 x.y ∧ admissibleWeights x.s x.t

def adjustedDegree3 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := LocalDegreeBounds.adjustedDegree3 d a.q (a.move z •
    a.Λ) T

def residueStep (z : ι → ℤ) (s t : WittCoordinateIndex dep → ℝ≥0) (b : ℝ) : ResidueSubobjectFamily A n (PairedCoordinateIndex dep) :=
  fun P E => (K.level.admissibleFamily P (shearAndScaleResidues a.q a.exponent2 z E) (G.wt dep s t)).step b

def approximatesResidues (T : A.M.Sub Unit) (U : ResidueSubobjectFamily A n (PairedCoordinateIndex dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.Generated T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.HoldsOutsideExceptions (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, NondegenerateModApprox ((P : ℕ) ^ n) a.frame E (90 * K.π) → ValuedLattice.dist2 (A.red P T) (U P E) ≤ ϱ

def invariantUnderFrameStabilizer (U : ResidueSubobjectFamily A n (PairedCoordinateIndex dep)) : Prop :=
  ∀ P ∈ K.level.candidatePrimes, P ≠ a.q → ∀ E, Uniform2 (fun ω α => E α ω) →
    ∀ h : finiteRenamingGroup, (∀ α, rename2 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure StageRepresentatives where
  rep : (WittCoordinateIndex dep → ℝ≥0) → (WittCoordinateIndex dep → ℝ≥0) → A.M.F
  level : (WittCoordinateIndex dep → ℝ≥0) → (WittCoordinateIndex dep → ℝ≥0) → ℝ → ℤ
  isFinite : ∀ s t, A.isFiniteBasic (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.smallFiltration (rep s t) ∧
    K.representsWeights a.frame (G.wt dep s t) (rep s t) (K.levelLambdaDivPow 60) 100 1 ∧
    d.D (rep s t) ≤
      K.weightedMass a.offset7 (G.wt dep s t) + K.levelLambdaDivPow 60 * K.lambdaScale * K.J ∧
    norm2 (rep s t).centerByFirstMoment ≤ K.Q * K.lambdaScale ∧
    LocalDegreeBounds.adjustedFiltrationDegree d a.q a.Λ (rep s t) ≤ 2 * K.levelLambdaDivPow 9 * K.lambdaScale * K.J
  levelBounds : ∀ s t b, b * K.levelScale ≤ level s t b ∧
    level s t b ≤ b * K.levelScale + 2 * K.levelLambdaDivPow 4
  lowerBound3 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.levelLambdaDivPow 4 * K.J) ≤ LocalDegreeBounds.adjustedDegree3 d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def StageRepresentatives.stageSubobject (V : a.StageRepresentatives) (x : G.StageDatum dep (ι → ℤ)) : A.M.Sub Unit :=
  LocalDegreeBounds.renameSubobject A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def StageRepresentatives.stageResidueFamily (V : a.StageRepresentatives) (x : G.StageDatum dep (ι → ℤ)) :
    ResidueSubobjectFamily A n (PairedCoordinateIndex dep) :=
  a.residueStep x.y x.s x.t (V.level x.s x.t x.β)

end PrimeFrame

end ArithBounds.PrimeFrameApproximation
