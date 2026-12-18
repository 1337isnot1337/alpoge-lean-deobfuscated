/- Reading edition
Lifts arithmetic constraints to stage data indexed by tagged vertices and defines a valued
lattice model with comparison bounds for finite lists of expressions.
-/

import P.Arithmetic.S.ScaledCongruenceVanishingCriteria

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable (T : ArithmeticCore.RuleSystem)

def CoordinateFamily : Type := T.V × Bool
instance : Zero (CoordinateFamily T) := ⟨(T.o, false)⟩
abbrev TaggedStageDatum : Type := G.StageDatum T.dep (CoordinateFamily T)
def TaggedStageDatum.withinBounds (m : ℕ) (a : TaggedStageDatum T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧
    (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def TaggedStageDatum.isBaseOrdered (a : TaggedStageDatum T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def TaggedStageDatum.supportedAtVertex : Option T.V → TaggedStageDatum T → Prop
  | some z, a => a.y = (z, true) ∨ TaggedStageDatum.isBaseOrdered T a
  | none, a => a.y.2 = false
def up (s : InfiniteDepthScaling) (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) :
    LatticeExpression (TaggedStageDatum T) :=
  x.substituteAtoms fun a => G.InfiniteDepthScaling.S T.dep s (G.mapConstraint (fun v => ((v, b) : CoordinateFamily T)) a)

structure LatticeModel2 (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : TaggedStageDatum T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  pieceDiscrepancy : ArithmeticCore.SelectionRule T.ι T.V → ArithmeticCore.RulePiece T.ι T.V → 𝔏 → 𝔏 → ℝ
  hNonneg18 : ∀ x x' : LatticeExpression (TaggedStageDatum T), 0 ≤ io (x.eval val) (x'.eval val)
  rel_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', pieceDiscrepancy r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ValuedLattice.rel S S'
  pieceDiscrepancy_triangle : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', pieceDiscrepancy r f S S'' ≤ pieceDiscrepancy r f S S' + pieceDiscrepancy r f S' S''
  sup_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (TaggedStageDatum T)) S,
      pieceDiscrepancy r f (x.eval val ⊔ x'.eval val) S ≤
    pieceDiscrepancy r f (x.eval val) S + pieceDiscrepancy r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  inf_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (TaggedStageDatum T)) S,
      pieceDiscrepancy r f S (x.eval val ⊓ x'.eval val) ≤
    pieceDiscrepancy r f S (x.eval val) + pieceDiscrepancy r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : LatticeExpression (TaggedStageDatum T)), x.everyAtom (TaggedStageDatum.withinBounds T m) →
      atomCount x ≤ w → Ψ v (x.eval val) ≤ ε
  hPotential : ∀ v (x x' : LatticeExpression (TaggedStageDatum T)), Ψ v (x.eval val) + Ψ v (x'.eval val) +
      io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  hFlat8 : ∀ v a, TaggedStageDatum.withinBounds T m a → TaggedStageDatum.supportedAtVertex T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, pieceDiscrepancy r f (val (G.InfiniteDepthScaling.translatedWeightTest T.dep s
      ((r.z, true) : CoordinateFamily T) {f.ϖ} r.θ))
    (val (G.InfiniteDepthScaling.translatedWeightTest T.dep s (0 : CoordinateFamily T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville2 : ∀ r ∈ T.rules, ∀ x x' : LatticeExpression (TaggedStageDatum T),
      x.everyAtom (TaggedStageDatum.withinBounds T m) → x'.everyAtom (TaggedStageDatum.withinBounds T m) →
      x.everyAtom (TaggedStageDatum.supportedAtVertex T (some r.z)) →
    x'.everyAtom (TaggedStageDatum.supportedAtVertex T none) → atomCount x + atomCount x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.InfiniteDepthScaling.weightCutTest T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * ValuedLattice.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => pieceDiscrepancy r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] LatticeModel2.rk

def LatticeModel2.approximatesStageValues {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι →
    ℝ} {w : ℕ} {ε : ℝ} (L : LatticeModel2 T s m dp w ε)
    (𝒲 : List (LatticeExpression (TaggedStageDatum T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} (ζ : GrowthScaleModels.PrimePowerCombination W T.n)
        (σ : ℝ) (E : G.PairedCoordinateIndex T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n))
    (values2 : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |ValuedLattice.val (x.eval L.val) -
    ValuedLattice.val ((x.map (G.StageDatum.map fun v : CoordinateFamily T =>
        values2 v.1)).eval (G.stageSubspace ζ E σ))| ≤ atomCount x * ε

variable {T}
structure satisfiesStageHypotheses (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) : Prop where
  wf : T.WellFormed
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  hOneLeMulN : 1 ≤ m * s.N

variable (T)
def LatticeModel2.ev {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : LatticeModel2 T s m dp w ε) (b : Bool)
    (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end ArithmeticCore.E.LiftedConstraints
