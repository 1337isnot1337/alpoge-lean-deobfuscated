import RationalAbc.LocalEstimate.LengthBridge
import RationalAbc.LocalRanks

/-!
# The rank tests evaluate the same words as the local estimate

Project 11, P.M38138:43–88. The integer selection argument expands a
constraint into a tree of rank tests. The local estimate expands it into
a tree of weighted filtration steps. The shapes agree even in the empty
digit case. First match the common box and boundary, then the two kinds
of leaf. Finally commute evaluation with the change of alphabet.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.Coordinates
open Preliminary.Selection
namespace PrimeGeometry.Estimates

section Expansion
open ResidueEvaluation
variable {ι V : Type} {dep : ι → ℕ}

def readRank : LocalEstimate.LatticeExpression (RankConstraint dep V) →
    LatticeExpression (WeightedStep dep V)
  | .atom x => .atom ⟨x.y, x.s, x.t, x.β⟩
  | .sup x y => .sup (readRank x) (readRank y)
  | .inf x y => .inf (readRank x) (readRank y)

private theorem read_meet (x : LocalEstimate.LatticeExpression (RankConstraint dep V)) (xs : List (LocalEstimate.LatticeExpression (RankConstraint dep V))) :
    readRank (meetList x xs) = .meetList (readRank x) (xs.map readRank) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact congrArg (LatticeExpression.inf (readRank y)) ih

private theorem read_join (x : LocalEstimate.LatticeExpression (RankConstraint dep V)) (xs : List (LocalEstimate.LatticeExpression (RankConstraint dep V))) :
    readRank (.joinList x xs) = .joinList (readRank x) (xs.map readRank) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact congrArg (LatticeExpression.sup (readRank y)) ih

def geometryScales (s : LocalEstimate.LocalParameters) : LocalScales :=
  ⟨s.A, s.ε, s.A_pos, s.ε_pos⟩

variable (dep) (s : LocalEstimate.LocalParameters) [Fintype ι] [DecidableEq ι]

section
variable [Zero V]

private theorem read_box :
    readRank (box dep s (V := V)) = ResidueEvaluation.LocalScales.envelope dep (geometryScales s) := by
  unfold box ResidueEvaluation.LocalScales.envelope
  generalize h : (Finset.univ : Finset (Digit dep)).toList = L
  -- The two alphabets use definitionally equal names for the same digits.
  have h' : (Finset.univ : Finset (WeightedCount.Support.WittCoordIdx dep)).toList =
      (show List (WeightedCount.Support.WittCoordIdx dep) from L) := h
  rw [h']
  cases L with
  | nil => rfl
  | cons b l =>
    rw [read_meet]
    erw [List.map_map]
    rfl

private theorem read_margin :
    readRank (margin dep s (V := V)) = ResidueEvaluation.LocalScales.boundaryWord dep (geometryScales s) := by
  unfold margin ResidueEvaluation.LocalScales.boundaryWord
  refine congrArg₂ LatticeExpression.inf (read_box dep s) ?_
  rw [read_join, List.map_map]
  rfl

private theorem read_expand (a : LocalEstimate.Constraint ι V) :
    readRank (expand dep s a) = ResidueEvaluation.LocalScales.constraintWord dep (geometryScales s) (readAtom a) := by
  cases a <;> exact congrArg₂ LatticeExpression.sup
    (congrArg₂ LatticeExpression.inf (read_box dep s) rfl) (read_margin dep s)

end

theorem read_local_test (p n : ℕ) (y : V → ι → ℤ)
    (x : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)) :
    readRank (localTest dep s p n y x) =
      (readWord x).substitute fun a => ResidueEvaluation.LocalScales.constraintWord dep (geometryScales s)
        (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a) := by
  induction x with
  | atom a =>
    have h := read_expand dep s
      (LocalEstimate.mapPoint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)
    cases a <;> exact h  -- readAtom commutes with mapPoint by cases, giving mapConstraint.
  | sup l r hl hr => exact congrArg₂ LatticeExpression.sup hl hr
  | inf l r hl hr => exact congrArg₂ LatticeExpression.inf hl hr

end Expansion

section Evaluation
variable {ι V L : Type} {dep : ι → ℕ} [Lattice L]
open ResidueEvaluation

theorem read_rank_eval (f : WeightedStep dep V → L)
    (x : LocalEstimate.LatticeExpression (RankConstraint dep V)) :
    (readRank x).eval f = x.eval (fun a => f ⟨a.y, a.s, a.t, a.β⟩) := by
  induction x with
  | atom => rfl
  | sup x y hx hy => exact congrArg₂ (· ⊔ ·) hx hy
  | inf x y hx hy => exact congrArg₂ (· ⊓ ·) hx hy

end Evaluation

end PrimeGeometry.Estimates
end RationalAbcReading.LocalGeometry
