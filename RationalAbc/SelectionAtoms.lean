import RationalAbc.RuleSizes
import RationalAbc.LocalEstimate.PairConstraints

/-!
# Tagging points and expanding a rule

The tag distinguishes a source point from a small point at the same
vertex. Each original atom becomes a meet with a common box, followed
by a join with a common margin. Its leaves carry two weight functions
on Witt coordinates and a real threshold.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open RationalAbcReading.WeightedCount.Support

def meetList {α : Type} (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :=
  l.foldr LatticeExpression.inf x₀

section Coordinates
variable {ι : Type} (dep : ι → ℕ)

-- Project 11 · P.M38138 · line 17
def slotOf {dep : ι → ℕ} (β : WittCoordIdx dep) : ι := β.1.1

-- Project 11 · P.M38138 · lines 30–37
open Classical in
def coordinateCount [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : WittCoordIdx dep => slotOf β ∈ T).card

structure RankConstraint (V : Type) where
  y : V
  s : WittCoordIdx dep → ℝ≥0
  t : WittCoordIdx dep → ℝ≥0
  β : ℝ

variable (s : LocalParameters) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

-- Project 11 · P.M38138 · lines 55–75
def diagonal (β : WittCoordIdx dep) (α : ℝ) : RankConstraint dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def cutoff (ω : ι → ℝ≥0) (γ : ℝ) : RankConstraint dep V := ⟨0, 0, fun β => ω (slotOf β), γ * s.N⟩

def point (z : V) (T : Finset ι) (θ : ℝ) : RankConstraint dep V :=
  ⟨z, fun β => if slotOf β ∈ T then 1 else 0, 0, coordinateCount dep T * s.A - θ * s.N⟩

def slotPair (β : WittCoordIdx dep) : LatticeExpression (RankConstraint dep V) := .atom (diagonal dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def box : LatticeExpression (RankConstraint dep V) :=
  match (Finset.univ : Finset (WittCoordIdx dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => meetList (slotPair dep s β) (l.map (slotPair dep s))

def margin : LatticeExpression (RankConstraint dep V) :=
  box dep s ⊓ .joinList (.atom (cutoff dep s 1 1)) ((Finset.univ : Finset (WittCoordIdx dep)).toList.map fun β =>
    .atom (diagonal dep β (s.A + s.ε * s.N)))

def expand : Constraint ι V → LatticeExpression (RankConstraint dep V)
  | .atPoint z T θ => (box dep s ⊓ .atom (point dep s z T θ)) ⊔ margin dep s
  | .weightCut ω γ => (box dep s ⊓ .atom (cutoff dep s ω γ)) ⊔ margin dep s

end Coordinates

section Tags
variable (T : RuleSystem)

-- Project 11 · P.M64596 · lines 11–21
def Tagged : Type := T.V × Bool
instance : Zero (Tagged T) := ⟨(T.o, false)⟩
abbrev RankAtom : Type := RankConstraint T.dep (Tagged T)
def RankAtom.Bounded (m : ℕ) (a : RankAtom T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def RankAtom.Neutral (a : RankAtom T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def RankAtom.Allowed : Option T.V → RankAtom T → Prop
  | some z, a => a.y = (z, true) ∨ RankAtom.Neutral T a
  | none, a => a.y.2 = false
def up (s : LocalParameters) (b : Bool) (x : LatticeExpression (Constraint T.ι T.V)) : LatticeExpression (RankAtom T) :=
  x.bind fun a => expand T.dep s (mapPoint (fun v => ((v, b) : Tagged T)) a)

end Tags

variable {α β : Type}

theorem all_join {q : α → Prop} {x : LatticeExpression α} {l : List (LatticeExpression α)} :
    (LatticeExpression.joinList x l).All q ↔ x.All q ∧ ∀ y ∈ l, y.All q := by
  induction l with
  | nil => simp [LatticeExpression.joinList]
  | cons y l ih =>
    change (y.All q ∧ (LatticeExpression.joinList x l).All q) ↔ _
    rw [ih]
    simp [and_left_comm]

theorem all_meet {q : α → Prop} {x : LatticeExpression α} {l : List (LatticeExpression α)} :
    (meetList x l).All q ↔ x.All q ∧ ∀ y ∈ l, y.All q := by
  induction l with
  | nil => simp [meetList]
  | cons y l ih =>
    change (y.All q ∧ (meetList x l).All q) ↔ _
    rw [ih]
    simp [and_left_comm]

theorem all_bind {q : α → Prop} {q' : β → Prop} {g : α → LatticeExpression β}
    {x : LatticeExpression α} (hg : ∀ a, q a → (g a).All q') (hx : x.All q) :
    (x.bind g).All q' := by
  induction x with
  | atom a => exact hg a hx
  | sup _ _ ih ih' | inf _ _ ih ih' => exact ⟨ih hx.1, ih' hx.2⟩

theorem all_mono {q q' : α → Prop} {x : LatticeExpression α} (hx : x.All q)
    (h : ∀ a, q a → q' a) : x.All q' := by
  induction x with
  | atom a => exact h a hx
  | sup _ _ ih ih' | inf _ _ ih ih' => exact ⟨ih hx.1, ih' hx.2⟩

theorem leaves_pos (x : LatticeExpression α) : 0 < leafCount x := by
  induction x <;> simp only [leafCount] <;> omega

end Selection

end RationalAbcReading.Preliminary
