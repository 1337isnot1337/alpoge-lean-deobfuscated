import RationalAbc.SelectionAtoms

/-!
# The box and the target in any lattice

A tagged expansion stays inside every coordinate of the box.
The target contains both the cutoff and each factor intersected
with its origin test. These order relations are independent of
which lattice and rank function will be selected.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open RationalAbcReading.WeightedCount.Support

section Evaluation
variable {α β L : Type} [Lattice L] (f : α → L)

-- Project 11 · P.M41727 · lines 40–42
theorem eval_atom (a : α) : (LatticeExpression.atom a).eval f = f a := rfl
theorem eval_sup (x y : LatticeExpression α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
theorem eval_inf (x y : LatticeExpression α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl

-- Project 11 · P.M41727 · lines 47–51
theorem eval_bind (h : β → L) (g : α → LatticeExpression β) (x : LatticeExpression α) : (x.bind g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'

-- Project 11 · P.M41727 · lines 83–92
theorem join_le {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    (LatticeExpression.joinList x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [LatticeExpression.joinList]
  | cons y l ih => simp only [LatticeExpression.joinList, List.foldr_cons, LatticeExpression.eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem le_meet {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    b ≤ (meetList x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [meetList]
  | cons y l ih => simp only [meetList, List.foldr_cons, LatticeExpression.eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto

end Evaluation

-- Project 11 · P.M62161 · lines 9–54
private theorem expand_le_box (T : RuleSystem) (s : LocalParameters) {𝔏 : Type} [Lattice 𝔏]
    (val : RankAtom T → 𝔏) (a : Constraint T.ι (Tagged T)) :
    (expand T.dep s a).eval val ≤ (box T.dep s : LatticeExpression (RankAtom T)).eval val := by
  cases a <;>
  · rw [expand, eval_sup, eval_inf, margin, eval_inf]
    exact sup_le inf_le_left inf_le_left

theorem up_le_box (T : RuleSystem) (s : LocalParameters) {𝔏 : Type} [Lattice 𝔏]
    (val : RankAtom T → 𝔏) (b : Bool) (x : LatticeExpression (Constraint T.ι T.V)) :
    (up T s b x).eval val ≤ (box T.dep s : LatticeExpression (RankAtom T)).eval val := by
  rw [up, eval_bind]
  induction x with
  | atom a => exact expand_le_box T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem box_le_single (T : RuleSystem) (s : LocalParameters) {𝔏 : Type} [Lattice 𝔏]
    (val : RankAtom T → 𝔏) (β : WittCoordIdx T.dep) :
    (box T.dep s : LatticeExpression (RankAtom T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have slotPair_le (β : WittCoordIdx T.dep) :
      (slotPair T.dep s β : LatticeExpression (RankAtom T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [slotPair, eval_inf, eval_atom, eval_atom]
    exact inf_le_right
  unfold box
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (slotPair_le β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((le_meet val).1 le_rfl).1
    · exact ((le_meet val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem target_parts (T : RuleSystem) (s : LocalParameters) {𝔏 : Type} [Lattice 𝔏]
    (val : RankAtom T → 𝔏) (r : Rule T.ι T.V) :
    (up T s false (.atom (.weightCut r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, eval_bind]
  refine ⟨((join_le _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← eval_inf]
  exact ((join_le _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end Selection

end RationalAbcReading.Preliminary
