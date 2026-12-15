/- Reading edition
Defines submodule blocks of p-adic level vectors, tame and cofinite blocks, log relative
indices, diagonal splittings, and Gaussian modular embedding structures assigning
lattice-valued vectors to blocks with prescribed Gram pairings.
-/

module
public import P.PrimeCoordinates.E.EvenOddShearCompatibilityPart2
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.Auxiliary.P.PrimePowerFiltrationCombinationLawsPart2

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone CompleteCATZeroSpace PrimeCoordinates

section Modules
variable {p m : ℕ}

abbrev Condition (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (LevelVector p m)

def isCofinite (N : Condition p m) : Prop := ∀ᶠ l in atTop, basisVector l ∈ N

def isTame (N : Condition p m) : Prop := N.FG ∨ isCofinite N

def logRelIndex (A B : Condition p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def modularAction (g : LinearGroup p m) (N : Condition p m) : Condition p m := N.map g.1.toLinearMap

def linearCombo (a : LevelVector p m) (j : ℕ) : Condition p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def diagonal2 (g : LinearGroup p m) {d : ℕ} (j : Fin d → ℕ) : Condition p m := ⨆ l : Fin d, linearCombo (PrimeCoordinates.survives g l) (j l)

def eventually_low_gap_top (g : LinearGroup p m) (d : ℕ) : Condition p m := Submodule.span _ (PrimeCoordinates.survives g '' Set.Ici d)

def hyp (g : LinearGroup p m) (l : ℕ) : Condition p m := Submodule.span _ (PrimeCoordinates.survives g '' {l}ᶜ)

def Split2 (g : LinearGroup p m) (N : Condition p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = diagonal2 g j ∨ N = diagonal2 g j ⊔ eventually_low_gap_top g d)

def compatibleAt (g : LinearGroup p m) (l : ℕ) (N : Condition p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (isCofinite N ∧ PrimeCoordinates.survives g l ∈ N)

def skewLattice (g : LinearGroup p m) (s : ZMod (p ^ (m + 1))) : Condition p m :=
  Submodule.span _ {PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1, (p : ZMod (p ^ (m + 1))) • PrimeCoordinates.survives g 1}

end Modules

inductive Cone {L : Type} [CompleteValuedLattice L] (gen : Set (Filtration2 L)) : Filtration2 L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def MatchedGenerated {L : Type} [CompleteValuedLattice L] (y : Filtration2 L) : Prop := y.extendedGroupLaw = gaussianReal 0 (norm2 y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def threePointFun {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (a b c : M.F) (v : OnePoint (PrimeFieldClosure p)) : M.F :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

open Classical in
def threePoints (p : ℕ) [Fact p.Prime] : Finset (OnePoint (PrimeFieldClosure p)) :=
  {((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty}

structure IsModularEmbedding (m : ℕ) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : Condition p m → M.F) : Prop where
  mass : M.mass2 = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', isTame N → isTame N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  gram_fg_fg : ∀ N N' : Condition p m, N.FG → N'.FG → pairing2 (ζ N) (ζ N') = κ * logRelIndex (N ⊓ N') ⊥
  gram_fg_cofinite : ∀ N C : Condition p m, N.FG → isCofinite C → pairing2 (ζ N) (ζ C) = -(κ * logRelIndex N C)
  gram_cofinite_cofinite : ∀ C C' : Condition p m, isCofinite C → isCofinite C' → pairing2 (ζ C) (ζ C') = κ * logRelIndex ⊤ (C ⊔ C')

structure IsGaussianEmbedding (m : ℕ) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : Condition p m → M.F) : Prop extends IsModularEmbedding m κ ζ where
  flat : ∀ g, FlatSubcone {y | Cone (ζ '' {N | Split2 g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | Split2 g N}) y → MatchedGenerated y
  base : ∀ g, projectiveLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.survives g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.survives g 1}))) =
    projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.survives g 0 + PrimeCoordinates.survives g 1})) (ζ (.span _ {PrimeCoordinates.survives g 1})))
  fibre_property : ∀ g (s : ZMod p),
    supportFiberLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.survives g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.survives g 1}))) (embed2 p s) =
      ζ (.span _ {PrimeCoordinates.survives g 0, PrimeCoordinates.survives g 1}) ⊞₂ ζ (skewLattice g s.val)

structure TorusOrbits (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) where
  act : FiniteRankModel.GroupAction2 (LinearGroup p m) Ω
  ζ : Condition p m → Ω.F
  additionLawsExistIff : IsGaussianEmbedding m κ ζ
  hEquivariant : ∀ g N, isTame N → act.toFiltration3 g (ζ N) = ζ (modularAction g N)
  hExistsOpposite : ∀ g l j, j ≤ m + 1 → ∃ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim φ) (o : M.F),
    Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ (h Unit) (ζ (linearCombo (PrimeCoordinates.survives g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = linearCombo (PrimeCoordinates.survives g l) j') ∨ compatibleAt g l N →
      Filtration2.CancelsOnSteps (FiniteRankModel.mapFiltration φ (h Unit) (ζ (linearCombo (PrimeCoordinates.survives g l) j))) o (FiniteRankModel.mapFiltration φ (h Unit) (ζ N))

variable [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

structure BlockData (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) where
  Ω : σ → FiniteRankModel.{0} (PrimeFieldClosure p)
  X : ∀ β, TorusOrbits (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toSubmoduleModel.Hom W.M.toSubmoduleModel
  size2 : ∀ β, FiniteRankModel.PreservesDim (φ β)
  trace_zero_on_real_span : ∀ β β' N N', β ≠ β' → isTame N → isTame N' →
    pairing2 (FiniteRankModel.mapFiltration (φ β) (size2 β Unit) ((X β).ζ N)) (FiniteRankModel.mapFiltration (φ β') (size2 β' Unit) ((X β').ζ N')) = 0
  shiftValue : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    FiniteRankModel.mapFiltration (φ β) (size2 β Unit) ((X β).ζ (linearCombo (basisVector 0 + reduce2 p (j β + 1) y • basisVector 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  unitValue : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    FiniteRankModel.mapFiltration (φ β) (size2 β Unit) ((X β).ζ (linearCombo (basisVector 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure IsAdmissibleZeta (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → MatchedGenerated (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)),
    (∀ β, j β < n) → Uniform2 (fun ω α => E α ω) → Nonempty (BlockData ζ κ j E)

end AuxiliaryTheory.CoordinateModels
