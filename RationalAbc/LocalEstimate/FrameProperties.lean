import RationalAbc.LocalEstimate.FrameDiagonalization
import RationalAbc.LocalEstimate.BlockMetric
import RationalAbc.LocalEstimate.GaussianCouplings
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Regularity on every frame

Rational abc, archive P.M30832:44–79. Diagonal assignments generate the
cone by zero, nonnegative scaling and the cone sum. We parameterize the
two limit operations of P.M81457:16–18 and P.M67832:41–43 independently.
A constant interpolate satisfies base. The evaluate field supplies the
residue expression, with no assertion that it recovers the input at a node.
Both operations can inspect all of atThreeNodes, which is c off {0, 1}.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule

universe u
structure FrameOperations {p : ℕ} [Fact p.Prime] (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) where
  Target : Type u
  interpolate : Finset (OnePoint (PrimeFieldClosure p)) →
    (OnePoint (PrimeFieldClosure p) → Ω.UnitFiltration) → Target
  evaluate : Finset (OnePoint (PrimeFieldClosure p)) →
    (OnePoint (PrimeFieldClosure p) → Ω.UnitFiltration) →
      OnePoint (PrimeFieldClosure p) → Ω.UnitFiltration

-- P.M67832:44–48
def primeFrameNode (p : ℕ) [Fact p.Prime] : OnePoint (ZMod p) ↪ OnePoint (PrimeFieldClosure p) :=
  ⟨OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)),
    Option.map_injective (algebraMap (ZMod p) (PrimeFieldClosure p)).injective⟩

inductive DiagonalCone {L : Type} [CompleteValuedLattice L] (gen : Set (LatticeFiltration L)) : LatticeFiltration L → Prop
  | gen {y} : y ∈ gen → DiagonalCone gen y
  | zero : DiagonalCone gen 0
  | box {y y'} : DiagonalCone gen y → DiagonalCone gen y' → DiagonalCone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : DiagonalCone gen y → DiagonalCone gen (c • y)


variable {p : ℕ} [Fact p.Prime]

open Classical in
def atThreeNodes {M : ValuedSpace.{0} (PrimeFieldClosure p)} (a b c : M.UnitFiltration) (v : OnePoint (PrimeFieldClosure p)) : M.UnitFiltration :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

open Classical in
def threeNodes (p : ℕ) [Fact p.Prime] : Finset (OnePoint (PrimeFieldClosure p)) :=
  {((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty}

structure FrameLaws (m : ℕ) {M : ValuedSpace.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : BlockSubmodule p m → M.UnitFiltration) (ops : FrameOperations M) : Prop extends BlockLaws m κ ζ where
  flat : ∀ g, FlatCone {y | DiagonalCone (ζ '' {N | DiagonalIn g N}) y}
  normal : ∀ g y, DiagonalCone (ζ '' {N | DiagonalIn g N}) y → CenteredGaussian y
  base : ∀ g, ops.interpolate (threeNodes p) (atThreeNodes (ζ (.span _ {frameVector g 0})) (ζ (twistedPlane g 1)) (ζ (.span _ {frameVector g 1}))) =
    ops.interpolate (threeNodes p) (atThreeNodes (ζ (twistedPlane g 0)) (ζ (.span _ {frameVector g 0 + frameVector g 1})) (ζ (.span _ {frameVector g 1})))
  residue : ∀ g (s : ZMod p),
    ops.evaluate (threeNodes p) (atThreeNodes (ζ (.span _ {frameVector g 0})) (ζ (twistedPlane g 1)) (ζ (.span _ {frameVector g 1}))) (primeFrameNode p s) =
      ζ (.span _ {frameVector g 0, frameVector g 1}) ⊞₂ ζ (twistedPlane g s.val)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
