/- Reading edition
Constructs a controlled tensor attaching branch tensors to a canonical block and a lifted
tensor with labels, defines an injective splitting map between their states preserving
entries and weights, and proves mutual reachability.
-/

module

public import P.Auxiliary.L.LiftedBlockMergeComparison

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus

section tot
variable (a : WeightedTensor) {M : Type} [Fintype M] (v₀ : a.V)

private theorem upperStack_attach {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlane)
    (z) : (a.diagonalColorTensor v₀ c q).UpperStack z = a.UpperStack fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [WeightedTensor.UpperStack, WeightedTensor.diagonalColorTensor, Fintype.sum_sum_type]

private theorem upperStack_attachFamily (c : a.X v₀ → M) (Y : M → WeightedTensor)
    (z : ∀ v, (a.attachFamily v₀ c Y).X v) : (a.attachFamily v₀ c Y).UpperStack z = a.UpperStack (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).w0 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [WeightedTensor.UpperStack, WeightedTensor.attachFamily, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : WeightedTensor := WeightedTensor.scaleParameter (V := Empty) Unit Empty.elim

theorem triv_T (x) : triv.T x = 1 := by simp [triv, WeightedTensor.scaleParameter]

theorem triv_T_ne_zero : triv.T ≠ 0 := fun h => by
  simpa [triv_T] using congrFun h fun e => Empty.elim e

namespace Condition
variable {H : LabelSpace} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def rightBlankBlock (H : LabelSpace) (K : Type) [Fintype K] : Condition H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : Condition H K') (Z : Condition H K) (h s : ℝ)

def branchSelector : Bool → WeightedTensor := Bool.rec triv (P.toTensor3 h h)

def controlledTensor : WeightedTensor := ((rightBlankBlock H K ⊞ Z).toTensor3 h s).attachFamily .o (component2 (rightBlankBlock H K) Z h s .o) (branchSelector P h)

def liftedTensor : WeightedTensor := ((P.liftIndex K ⊞ Z).toTensor3 h s).diagonalColorTensor .o (component2 (P.liftIndex K) Z h s .o) H.d

def liftedState (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (liftedTensor P Z h s).X v := Sum.rec (CellSide.assemble2 a b k x) β

def attachedState (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.toTensor3 h h).X v)) : ∀ v, (controlledTensor P Z h s).X v :=
  Sum.rec (CellSide.assemble2 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem exists_liftedState (x : ∀ v, (liftedTensor P Z h s).X v) :
    ∃ a b k y β, x = liftedState P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.auxiliaryBlockCompatibility l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem exists_attachedState (x : ∀ v, (controlledTensor P Z h s).X v) : ∃ a b k x' y, x = attachedState P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.auxiliaryBlockCompatibility l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def innerState (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.toTensor3 h h).X v) :=
  CellSide.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def blankOut (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (liftedTensor P Z h s).X v) : ∀ v, (controlledTensor P Z h s).X v :=
  attachedState P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (blankOut (fun l => x (.inl (.auxiliaryBlockCompatibility l))) fun l => x (.inr l))
    (innerState P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.auxiliaryBlockCompatibility l))) fun l => x (.inr l))

theorem split_liftedState (a b k x β) : split P Z h s (liftedState P Z h s a b k x β) =
    attachedState P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankOut x β) (innerState P Z h a b x β) :=
  rfl

theorem split_loc : Loc (liftedTensor P Z h s) (controlledTensor P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.auxiliaryBlockCompatibility l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.auxiliaryBlockCompatibility l)) rfl)

theorem split_injective : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_liftedState P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := exists_liftedState P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, blankOut x β l = blankOut x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.auxiliaryBlockCompatibility l)), e (.inr ⟨true, .auxiliaryBlockCompatibility l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have hCompEq : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [blankOut] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (hCompEq l).1
  obtain rfl : β = β' := funext fun l => (hCompEq l).2
  rfl

open Classical in
theorem T_liftedState (a b k x β) : (liftedTensor P Z h s).T (liftedState P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.liftIndex K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem single_true_of_some {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (CellSide.assemble2 a' b' k' x' v)) :
    WeightedTensor.embedBranch (X := fun m => (branchSelector P h m).X) true (branchSelector P h true).T
      (fun p => attachedState P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (single_eq (i := true) (x := CellSide.assemble2 a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem single_false_of_none {a b k x y} (hy : ∀ v, y v = none) :
    WeightedTensor.embedBranch (X := fun m => (branchSelector P h m).X) false (branchSelector P h false).T
      (fun p => attachedState P Z h s a b k x y (.inr p)) = 1 :=
  (single_eq (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (triv_T _)

theorem T_attachedState (a b k x y) : (controlledTensor P Z h s).T (attachedState P Z h s a b k x y) = (rightBlankBlock H K ⊞ Z).T a b k x *
    WeightedTensor.embedBranch (X := fun m => (branchSelector P h m).X) a.isLeft (branchSelector P h a.isLeft).T
      fun p => attachedState P Z h s a b k x y (.inr p) :=
  rfl

theorem attachedState_cases {a b k x y} (hx : (controlledTensor P Z h s).T (attachedState P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (CellSide.assemble2 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := single_ne_zero_cases h2
    obtain ⟨a', b', k', x'', rfl⟩ := CellSide.exists_assemble_eq x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (single_ne_zero_cases h2).1 true v fun e => Bool.noConfusion e⟩

theorem split_left (a b k' k x) :
    split P Z h s (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      attachedState P Z h s (.inl ()) (.inl k) k H.blank fun v => some (CellSide.assemble2 a b k' x v) := by
  rw [split_liftedState]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem split_right (a b k x) :
    split P Z h s (liftedState P Z h s (.inr a) (.inr b) k x fun _ => false) =
      attachedState P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_liftedState]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem split_cases_of_T_ne_zero (x) (hx : (controlledTensor P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (liftedState P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := exists_attachedState P Z h s x
  rcases attachedState_cases P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [split_left, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [split_right, funext hy]⟩

theorem liftedState_cases (x) (hx : (liftedTensor P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = liftedState P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := exists_liftedState P Z h s x
  rw [T_liftedState] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem T_split_left (a b k' k x) :
    (liftedTensor P Z h s).T (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (controlledTensor P Z h s).T
        (split P Z h s (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [T_liftedState, split_left, T_attachedState]
  simp [single_true_of_some P Z h s (y := fun v => some (CellSide.assemble2 a b k' x v)) fun _ => rfl, Condition.add]

theorem T_split_right (a b k x) :
    (liftedTensor P Z h s).T (liftedState P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (controlledTensor P Z h s).T (split P Z h s (liftedState P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [T_liftedState, split_right, T_attachedState]
  simp [single_false_of_none P Z h s (y := fun _ => none) fun _ => rfl, Condition.add]

theorem T_eq_T_split (x) : (liftedTensor P Z h s).T x = (controlledTensor P Z h s).T (split P Z h s x) := by
  by_cases hx : (liftedTensor P Z h s).T x = 0
  · by_contra hNonzero
    rw [hx] at hNonzero
    rcases split_cases_of_T_ne_zero P Z h s _ (Ne.symm hNonzero) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := split_injective P Z h s e <;> simp_all [T_split_left, T_split_right]
  rcases liftedState_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [T_split_left P Z h s a b k' k y, T_split_right P Z h s a b k y]

theorem weight_attachedState (a b k x y) : (controlledTensor P Z h s).UpperStack (attachedState P Z h s a b k x y) =
    (rightBlankBlock H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.toTensor3 h h).wt v) := by
  have : IsEmpty (branchSelector P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (branchSelector P h m).w0 = 0 := fun m => by cases m <;> rfl
  refine (upperStack_attachFamily ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (branchSelector P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (weight_toTensor_assemble (rightBlankBlock H K ⊞ Z) h s a b k x)

theorem weight_eq_weight_split (x) (hx : (liftedTensor P Z h s).T x ≠ 0) :
    (liftedTensor P Z h s).UpperStack x = (controlledTensor P Z h s).UpperStack (split P Z h s x) := by
  rcases liftedState_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.toTensor3 h h).wt v (CellSide.assemble2 a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (weight_toTensor_assemble P h h a b k' y)
    refine ((upperStack_attach ..).trans (weight_toTensor_assemble _ h s _ _ k y)).trans ?_
    rw [split_left, weight_attachedState]
    simp [hP, H.weight_blank, liftIndex, rightBlankBlock]
  · refine ((upperStack_attach ..).trans (weight_toTensor_assemble _ h s _ _ k y)).trans ?_
    rw [split_right, weight_attachedState]
    simp

theorem lifted_attached_equivalent : (liftedTensor P Z h s).Reaches (controlledTensor P Z h s) ∧ (controlledTensor P Z h s).Reaches (liftedTensor P Z h s) :=
  degenerates_both_of_injective _ (split_loc P Z h s) (split_injective P Z h s) (T_eq_T_split P Z h s)
    (fun x hx => (split_cases_of_T_ne_zero P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (weight_eq_weight_split P Z h s)

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
