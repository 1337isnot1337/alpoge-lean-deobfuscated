/- Reading edition
Index each Witt coordinate by its slot and depth and attach two sample values. A
shear adds the slot value times the second sample to the first. These
coordinates turn weighted constraints into lattice expressions.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
import P.CoordinateModels.S.SpreadPredicateForFrames

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open AuxiliaryTheory.CoordinateModels (LatticeExpression PrimePowerPredicate InfiniteDepthScaling)

section CoordinateDepths
variable {ι : Type} (dep : ι → ℕ)

abbrev WittCoordinateIndex : Type := CoordinateModels.WittPolynomials.CoordIndex dep

def WittCoordinateIndex.slot {dep : ι → ℕ} (β : WittCoordinateIndex dep) : ι := β.1.1

def WittCoordinateIndex.digitDepth {dep : ι → ℕ} (β : WittCoordinateIndex dep) : ℕ := β.1.2

abbrev PairedCoordinateIndex : Type := WittCoordinateIndex dep × Bool

def shearCoordinates {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : PairedCoordinateIndex dep → M) : PairedCoordinateIndex dep → M
  | (β, false) => E (β, false) + y (WittCoordinateIndex.slot β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : WittCoordinateIndex dep → ℝ≥0) : PairedCoordinateIndex dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = WittCoordinateIndex.digitDepth q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def coordinateCountOverSlots [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : WittCoordinateIndex dep =>
    WittCoordinateIndex.slot β ∈ T).card

structure StageDatum (V : Type) where
  y : V
  s : WittCoordinateIndex dep → ℝ≥0
  t : WittCoordinateIndex dep → ℝ≥0
  β : ℝ

variable {dep}

def StageDatum.map {V V' : Type} (f : V → V') (x : StageDatum dep V) : StageDatum dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def stageSubspace [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p}
    {n : ℕ} (ζ : GrowthScaleModels.PrimePowerCombination W n) (E : PairedCoordinateIndex dep →
        PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ)
    (x : StageDatum dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (shearCoordinates dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def mapConstraint {V V' : Type} (f : V → V') : Constraint ι V → Constraint ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace InfiniteDepthScaling
variable (dep) (s : InfiniteDepthScaling) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def singleCoordinateTest (β : WittCoordinateIndex dep) (α : ℝ) : StageDatum dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def weightCutTest (ω : ι → ℝ≥0) (γ : ℝ) : StageDatum dep V := ⟨0, 0, fun β => ω (WittCoordinateIndex.slot β), γ * s.N⟩

def translatedWeightTest (z : V) (T : Finset ι) (θ : ℝ) : StageDatum dep V :=
  ⟨z, fun β => if WittCoordinateIndex.slot β ∈ T then 1 else 0, 0, coordinateCountOverSlots dep T * s.A - θ * s.N⟩

def slotCell (β : WittCoordinateIndex dep) : LatticeExpression (StageDatum dep V) :=
    .atom (singleCoordinateTest dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : LatticeExpression (StageDatum dep V) :=
  match (Finset.univ : Finset (WittCoordinateIndex dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .infList (slotCell dep s β) (l.map (slotCell dep s))

def baseLatticeExpr : LatticeExpression (StageDatum dep V) :=
  M dep s ⊓ .joinExpressions (.atom (weightCutTest dep s 1 1)) ((Finset.univ : Finset (WittCoordinateIndex dep)).toList.map fun β =>
    .atom (singleCoordinateTest dep β (s.A + s.ε * s.N)))

def S : Constraint ι V → LatticeExpression (StageDatum dep V)
  | .t z T θ => (M dep s ⊓ .atom (translatedWeightTest dep s z T θ)) ⊔ baseLatticeExpr dep s
  | .c ω γ => (M dep s ⊓ .atom (weightCutTest dep s ω γ)) ⊔ baseLatticeExpr dep s

end InfiniteDepthScaling

end CoordinateDepths

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def evalConstraintExpr (s : InfiniteDepthScaling) (ζ : GrowthScaleModels.PrimePowerCombination W n)
    (E : PairedCoordinateIndex dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : LatticeExpression (Constraint ι V)) : W.M.Sub Unit :=
  (x.substituteAtoms fun a => InfiniteDepthScaling.S dep s (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (stageSubspace ζ E σ)

end Mod

end ArithmeticCore.G
