/- Reading edition
Defines formal lattice expressions with evaluation, substitution, and finite joins
and meets. Introduces seven-slot StageDatum, sheared stageSubspace, Constraint,
and InfiniteDepthScaling compiling each constraint into a LatticeExpression.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels

inductive LatticeExpression (α : Type)
  | atom (a : α)
  | sup (x y : LatticeExpression α)
  | inf (x y : LatticeExpression α)

namespace LatticeExpression
variable {α β γ : Type}
instance : Max (LatticeExpression α) := ⟨sup⟩
instance : Min (LatticeExpression α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : LatticeExpression α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def substituteAtoms (f : α → LatticeExpression β) : LatticeExpression α → LatticeExpression β
  | atom a => f a
  | sup x y => sup (x.substituteAtoms f) (y.substituteAtoms f)
  | inf x y => inf (x.substituteAtoms f) (y.substituteAtoms f)
def map (f : α → β) (x : LatticeExpression α) : LatticeExpression β := x.substituteAtoms fun a => atom (f a)
def everyAtom (q : α → Prop) : LatticeExpression α → Prop
  | atom a => q a
  | sup x y => x.everyAtom q ∧ y.everyAtom q
  | inf x y => x.everyAtom q ∧ y.everyAtom q
def joinExpressions (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr sup x₀
def infList (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr inf x₀

section Evaluation4
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_atom (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_sup (x y : LatticeExpression α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_inf (x y : LatticeExpression α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem everyAtom_atom (q : α → Prop) (a : α) : (atom a).everyAtom q ↔ q a := Iff.rfl
@[simp] theorem compose_atom (g : α → LatticeExpression β) (a : α) : (atom a).substituteAtoms g = g a := rfl
@[simp] theorem compose_sup (g : α → LatticeExpression β) (x y : LatticeExpression α) : (x ⊔ y).substituteAtoms g =
    x.substituteAtoms g ⊔ y.substituteAtoms g := rfl
@[simp] theorem compose_inf (g : α → LatticeExpression β) (x y : LatticeExpression α) : (x ⊓ y).substituteAtoms g =
    x.substituteAtoms g ⊓ y.substituteAtoms g := rfl
theorem eval_compose (h : β → L) (g : α → LatticeExpression β) (x : LatticeExpression α) : (x.substituteAtoms g).eval h =
    x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem eval_map2 (h : β → L) (g : α → β) (x : LatticeExpression α) : (x.map g).eval h = x.eval (h ∘ g) := eval_compose h _ x
theorem compose_compose (g : α → LatticeExpression β) (h : β → LatticeExpression γ) (x : LatticeExpression α) :
    (x.substituteAtoms g).substituteAtoms h = x.substituteAtoms fun a => (g a).substituteAtoms h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem everyAtom.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : LatticeExpression α} (hx : x.everyAtom q) : x.everyAtom q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem everyAtom.substituteAtoms {q : α → Prop} {q' : β → Prop} {g : α → LatticeExpression β} (h : ∀ a, q a →
    (g a).everyAtom q') {x : LatticeExpression α}
    (hx : x.everyAtom q) : (x.substituteAtoms g).everyAtom q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem everyAtom.eval_mem2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : LatticeExpression α}
    (hx : x.everyAtom fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem everyAtom_supList (q : α → Prop) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (joinExpressions x₀ l).everyAtom q ↔ x₀.everyAtom q ∧ ∀ x ∈ l, x.everyAtom q := by
  induction l with
  | nil => simp [joinExpressions]
  | cons y l ih => simp only [joinExpressions, List.foldr_cons, everyAtom, List.forall_mem_cons] at ih ⊢; tauto
theorem everyAtom_infList (q : α → Prop) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (infList x₀ l).everyAtom q ↔ x₀.everyAtom q ∧ ∀ x ∈ l, x.everyAtom q := by
  induction l with
  | nil => simp [infList]
  | cons y l ih => simp only [infList, List.foldr_cons, everyAtom, List.forall_mem_cons] at ih ⊢; tauto
theorem supList_eval_le_iff {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    (joinExpressions x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [joinExpressions]
  | cons y l ih => simp only [joinExpressions, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem le_infList_eval_iff {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    b ≤ (infList x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [infList]
  | cons y l ih => simp only [infList, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem supList_compose (g : α → LatticeExpression β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (joinExpressions x₀ l).substituteAtoms g = joinExpressions (x₀.substituteAtoms g) (l.map (substituteAtoms g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem infList_compose (g : α → LatticeExpression β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (infList x₀ l).substituteAtoms g = infList (x₀.substituteAtoms g) (l.map (substituteAtoms g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end Evaluation4
end LatticeExpression

abbrev CoordinateFamily (A : Type) := Fin 7 → A
abbrev SevenSlotIndex (n : ℕ) := Option (Fin 6 × Fin n)
def SevenSlotIndex.slot {n : ℕ} : SevenSlotIndex n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def SevenSlotIndex.depth3 {n : ℕ} : SevenSlotIndex n → ℕ
  | none => 0
  | some q => q.2
abbrev SevenSlotBranch (n : ℕ) := SevenSlotIndex n × Bool
abbrev BranchDepthWeight (n : ℕ) := SevenSlotBranch n × Fin n → ℝ≥0

def pairedShear {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : CoordinateFamily A) (E : SevenSlotBranch n → M) : SevenSlotBranch n → M
  | (β, false) => E (β, false) + y β.slot • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : SevenSlotIndex n → ℝ≥0) : BranchDepthWeight n := fun q =>
  if (q.2 : ℕ) = q.1.1.depth3 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def sevenSlotCoordinateCount (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : SevenSlotIndex n => β.slot ∈ T).card

structure StageDatum (V : Type) (n : ℕ) where
  y : V
  s : SevenSlotIndex n → ℝ≥0
  t : SevenSlotIndex n → ℝ≥0
  β : ℝ
def StageDatum.map {V V' : Type} {n : ℕ} (f : V → V') (x : StageDatum V n) : StageDatum V' n := ⟨f x.y, x.s, x.t, x.β⟩
def StageDatum.hasNonzeroWeight {V : Type} {n : ℕ} (x : StageDatum V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def stageSubspace {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} (ζ :
    GrowthScaleModels.PrimePowerCombination W n)
    (E : SevenSlotBranch n → GrowthScaleModels.SampleDomain → ZMod (p ^ n)) (σ : ℝ) (x :
        StageDatum (CoordinateFamily (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (pairedShear x.y E) (wt x.s x.t)).step (x.β * σ)

inductive Constraint (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def Constraint.map {V V' : Type} (f : V → V') : Constraint V → Constraint V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def Constraint.withinBounds {V : Type} : Constraint V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure InfiniteDepthScaling where
  A : ℝ
  ε : ℝ
  A_pos : 0 < A
  ε_pos : 0 < ε

namespace InfiniteDepthScaling
variable (s : InfiniteDepthScaling) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem N_pos : 0 < s.N := div_pos s.ε_pos s.A_pos
def singleSlotDatum (β : SevenSlotIndex n) (α : ℝ) : StageDatum V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def cut2 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : StageDatum V n := ⟨0, 0, fun β => ω β.slot, γ * s.N⟩
def slotSubsetDatum (z : V) (T : Finset (Fin 7)) (θ : ℝ) : StageDatum V n :=
  ⟨z, fun β => if β.slot ∈ T then 1 else 0, 0, sevenSlotCoordinateCount n T * s.A - θ * s.N⟩
def M : LatticeExpression (StageDatum V n) :=
  .infList (.atom (singleSlotDatum n none s.A)) ((Finset.univ : Finset (SevenSlotIndex n)).toList.map fun β =>
    .atom (singleSlotDatum n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def baseLatticeExpr : LatticeExpression (StageDatum V n) :=
  s.M n ⊓ .joinExpressions (.atom (s.cut2 n 1 1)) ((Finset.univ : Finset (SevenSlotIndex n)).toList.map fun β =>
    .atom (singleSlotDatum n β (s.A + s.ε * s.N)))
def S : Constraint V → LatticeExpression (StageDatum V n)
  | .t z T θ => (s.M n ⊓ .atom (s.slotSubsetDatum n z T θ)) ⊔ s.baseLatticeExpr n
  | .c ω γ => (s.M n ⊓ .atom (s.cut2 n ω γ)) ⊔ s.baseLatticeExpr n
end InfiniteDepthScaling

end AuxiliaryTheory.CoordinateModels
