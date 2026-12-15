/- Reading edition
Defines submodule blocks of finitely supported p-adic vectors, split and diagonal
submodules, and modular and Gaussian embeddings whose Gram pairings are given by
logarithmic relative indices, assembled into torus orbit and block data.
-/

module
public import P.AuxiliaryBounds.E.EvenOddShearGrowthClosure
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.AuxiliaryBounds.H.HeightStatementInterpolationDefinitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
open _root_.AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PrimeCoordinates

section Modules
variable {p m : ℕ}

abbrev LatticeSubmodule (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (PrimePowerCoordSpace p m)

def EventuallyContainsBasis (N : LatticeSubmodule p m) : Prop := ∀ᶠ l in atTop, basisVector l ∈ N

def isTame (N : LatticeSubmodule p m) : Prop := N.FG ∨ EventuallyContainsBasis N

def logRelIndex (A B : LatticeSubmodule p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def modularAction (g : LinearGroup p m) (N : LatticeSubmodule p m) : LatticeSubmodule p m := N.map g.1.toLinearMap

def scaledCombination (a : PrimePowerCoordSpace p m) (j : ℕ) : LatticeSubmodule p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def diagonal2 (g : LinearGroup p m) {d : ℕ} (j : Fin d → ℕ) : LatticeSubmodule p m := ⨆ l : Fin d, scaledCombination (PrimeCoordinates.basisImage g l) (j l)

def eventually_low_gap_top (g : LinearGroup p m) (d : ℕ) : LatticeSubmodule p m := Submodule.span _ (PrimeCoordinates.basisImage g '' Set.Ici d)

def hyp (g : LinearGroup p m) (l : ℕ) : LatticeSubmodule p m := Submodule.span _ (PrimeCoordinates.basisImage g '' {l}ᶜ)

def Split2 (g : LinearGroup p m) (N : LatticeSubmodule p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = diagonal2 g j ∨ N = diagonal2 g j ⊔ eventually_low_gap_top g d)

def IsBelowHyperplane (g : LinearGroup p m) (l : ℕ) (N : LatticeSubmodule p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (EventuallyContainsBasis N ∧ PrimeCoordinates.basisImage g l ∈ N)

def shearLattice (g : LinearGroup p m) (s : ZMod (p ^ (m + 1))) : LatticeSubmodule p m :=
  Submodule.span _ {PrimeCoordinates.basisImage g 0 + s • PrimeCoordinates.basisImage g 1, (p : ZMod (p ^ (m + 1))) • PrimeCoordinates.basisImage g 1}

end Modules

inductive Cone {L : Type} [CompleteValuedLattice L] (gen : Set (Filtration2 L)) : Filtration2 L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def MatchedGenerated {L : Type} [CompleteValuedLattice L] (y : Filtration2 L) : Prop := y.extendedGroupLaw = gaussianReal 0 (norm2 y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def threePointCase {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (a b c : M.F) (v : OnePoint (PrimeFieldClosure p)) : M.F :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

open Classical in
def threePoints (p : ℕ) [Fact p.Prime] : Finset (OnePoint (PrimeFieldClosure p)) :=
  {((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty}

structure ModularValuation (m : ℕ) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : LatticeSubmodule p m → M.F) : Prop where
  mass : M.mass2 = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', isTame N → isTame N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  gramFgFg : ∀ N N' : LatticeSubmodule p m, N.FG → N'.FG → pairing2 (ζ N) (ζ N') = κ * logRelIndex (N ⊓ N') ⊥
  gramFgCofinite : ∀ N C : LatticeSubmodule p m, N.FG → EventuallyContainsBasis C → pairing2 (ζ N) (ζ C) = -(κ * logRelIndex N C)
  gramCofinite : ∀ C C' : LatticeSubmodule p m, EventuallyContainsBasis C → EventuallyContainsBasis C' → pairing2 (ζ C) (ζ C') = κ * logRelIndex ⊤ (C ⊔ C')

structure FlatModularValuation (m : ℕ) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : LatticeSubmodule p m → M.F) : Prop extends ModularValuation m κ ζ where
  flat : ∀ g, FlatSubcone {y | Cone (ζ '' {N | Split2 g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | Split2 g N}) y → MatchedGenerated y
  base : ∀ g, projectiveLimit p (threePoints p) (threePointCase (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (shearLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1}))) =
    projectiveLimit p (threePoints p) (threePointCase (ζ (shearLattice g 0)) (ζ (.span _ {PrimeCoordinates.basisImage g 0 + PrimeCoordinates.basisImage g 1})) (ζ (.span _ {PrimeCoordinates.basisImage g 1})))
  projRel : ∀ g (s : ZMod p),
    supportFiberLimit p (threePoints p) (threePointCase (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (shearLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1}))) (embed2 p s) =
      ζ (.span _ {PrimeCoordinates.basisImage g 0, PrimeCoordinates.basisImage g 1}) ⊞₂ ζ (shearLattice g s.val)

structure LatticeModel3 (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) where
  act : FiniteRankModel.GroupAction2 (LinearGroup p m) Ω
  ζ : LatticeSubmodule p m → Ω.F
  additionLawsExistIff : FlatModularValuation m κ ζ
  hEquivariant : ∀ g N, isTame N → act.toFiltration3 g (ζ N) = ζ (modularAction g N)
  existsModule : ∀ g l j, j ≤ m + 1 → ∃ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim φ) (o : M.F),
    Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ (h Unit) (ζ (scaledCombination (PrimeCoordinates.basisImage g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = scaledCombination (PrimeCoordinates.basisImage g l) j') ∨ IsBelowHyperplane g l N →
      Filtration2.CancelsOnSteps (FiniteRankModel.mapFiltration φ (h Unit) (ζ (scaledCombination (PrimeCoordinates.basisImage g l) j))) o (FiniteRankModel.mapFiltration φ (h Unit) (ζ N))

variable [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

structure EmbeddedModelFamily (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) where
  Ω : σ → FiniteRankModel.{0} (PrimeFieldClosure p)
  X : ∀ β, LatticeModel3 (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toSubmoduleModel.Hom W.M.toSubmoduleModel
  size2 : ∀ β, FiniteRankModel.PreservesDim (φ β)
  trace_zero_on_real_span : ∀ β β' N N', β ≠ β' → isTame N → isTame N' →
    pairing2 (FiniteRankModel.mapFiltration (φ β) (size2 β Unit) ((X β).ζ N)) (FiniteRankModel.mapFiltration (φ β') (size2 β' Unit) ((X β').ζ N')) = 0
  zetaCoordTwisted : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    FiniteRankModel.mapFiltration (φ β) (size2 β Unit) ((X β).ζ (scaledCombination (basisVector 0 + reduce2 p (j β + 1) y • basisVector 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  zetaCoordBasis : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    FiniteRankModel.mapFiltration (φ β) (size2 β Unit) ((X β).ζ (scaledCombination (basisVector 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure IsAdmissibleZeta (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, EffectiveMixedShimuraModelForm.CombinationAxioms ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → MatchedGenerated (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)),
    (∀ β, j β < n) → Uniform2 (fun ω α => E α ω) → Nonempty (EmbeddedModelFamily ζ κ j E)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
