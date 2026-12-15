/- Reading edition
Constructs an explicit state splitting map between a lifted block tensor and an attached
selector tensor, verifies it preserves entries and weights, and concludes the two tensors
degenerate to each other.
-/

module

public import P.Auxiliary.I.IndexLiftMerging

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus

section tot
variable (a : WeightedTensor) {M : Type} [Fintype M] (v₀ : a.V)

theorem upper_stack_attach_copies {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.diagonalColorTensor v₀ c q).UpperStack z = a.UpperStack fun v => z (.inl v) := by
  have : (a.diagonalColorTensor v₀ c q).UpperStack z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.w0 :=
    congrArg (· + a.w0) (Fintype.sum_sum_type _)
  simpa [WeightedTensor.UpperStack] using this

theorem weight_addVertexWeight (g : a.X v₀ → ℝ) (x) : (a.addWeightAt v₀ g).UpperStack x = a.UpperStack x + g (x v₀) := by
  have : (a.addWeightAt v₀ g).UpperStack x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w0 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, WeightedTensor.UpperStack]
  ring

theorem weight_attach (c : a.X v₀ → M) (Y : M → WeightedTensor) (z) : (a.attachFamily v₀ c Y).UpperStack z =
    a.UpperStack (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).w0 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.attachFamily v₀ c Y).UpperStack z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).w0 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.w0 := by
    refine (congrArg (· + a.w0) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, WeightedTensor.UpperStack]
  ring
end tot

def triv : WeightedTensor := WeightedTensor.scaleParameter (V := Empty) Unit Empty.elim

theorem triv_T (x) : triv.T x = 1 := by simp [triv, WeightedTensor.scaleParameter]

theorem triv_T_ne_zero : triv.T ≠ 0 := fun h => one_ne_zero ((triv_T fun u : Empty => u.elim).symm.trans (congrFun h _))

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

def liftedState (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (liftedTensor P Z h s).X v := Sum.rec (CellSide.assemble2 a b k x) β

def attachedState (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.toTensor3 h h).X v)) :
    ∀ v, (controlledTensor P Z h s).X v :=
  Sum.rec (CellSide.assemble2 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem exists_liftedState (x : ∀ v, (liftedTensor P Z h s).X v) : ∃ a b k y β, x = liftedState P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.auxiliaryBlockCompatibility l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem exists_attachedState (x : ∀ v, (controlledTensor P Z h s).X v) : ∃ a b k x' y, x = attachedState P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.auxiliaryBlockCompatibility l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def innerState (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.toTensor3 h h).X v) :=
  CellSide.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def blankOut (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (liftedTensor P Z h s).X v) : ∀ v, (controlledTensor P Z h s).X v :=
  attachedState P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (blankOut (fun l => x (.inl (.auxiliaryBlockCompatibility l))) fun l => x (.inr l))
    (innerState P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.auxiliaryBlockCompatibility l))) fun l => x (.inr l))

theorem split_liftedState (a b k x β) : split P Z h s (liftedState P Z h s a b k x β) =
    attachedState P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankOut x β) (innerState P Z h a b x β) := rfl

theorem split_loc : Loc (liftedTensor P Z h s) (controlledTensor P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.auxiliaryBlockCompatibility l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.auxiliaryBlockCompatibility l)) rfl)

theorem split_injective : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_liftedState P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := exists_liftedState P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have hSecondEq : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have hFirstEq : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have hSecondFstEq : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have hkEq : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.auxiliaryBlockCompatibility l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .auxiliaryBlockCompatibility l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [hkEq]

open Classical in
theorem T_liftedState (a b k x β) : (liftedTensor P Z h s).T (liftedState P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.liftIndex K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem single_true_of_some {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (CellSide.assemble2 a' b' k' x' v)) :
    WeightedTensor.embedBranch (X := fun m => (branchSelector P h m).X) true (branchSelector P h true).T (fun p => attachedState P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  single_eq (X := fun m => (branchSelector P h m).X) (i := true) (x := CellSide.assemble2 a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem single_false_of_none {a b k x y} (hy : ∀ v, y v = none) :
    WeightedTensor.embedBranch (X := fun m => (branchSelector P h m).X) false (branchSelector P h false).T (fun p => attachedState P Z h s a b k x y (.inr p)) = 1 :=
  (single_eq (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (triv_T _)

theorem T_attachedState (a b k x y) : (controlledTensor P Z h s).T (attachedState P Z h s a b k x y) = (rightBlankBlock H K ⊞ Z).T a b k x *
    WeightedTensor.embedBranch (X := fun m => (branchSelector P h m).X) a.isLeft (branchSelector P h a.isLeft).T fun p => attachedState P Z h s a b k x y (.inr p) :=
  rfl

theorem attachedState_cases {a b k x y} (hx : (controlledTensor P Z h s).T (attachedState P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (CellSide.assemble2 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [T_attachedState] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := single_ne_zero_cases (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := CellSide.exists_assemble_eq y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem split_left (a b k' k x) : split P Z h s (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    attachedState P Z h s (.inl ()) (.inl k) k H.blank fun v => some (CellSide.assemble2 a b k' x v) := by
  rw [split_liftedState]
  congr 1
  funext v
  cases v <;> rfl

theorem split_right (a b k x) : split P Z h s (liftedState P Z h s (.inr a) (.inr b) k x fun _ => false) =
    attachedState P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_liftedState]
  congr 1
  funext v
  cases v <;> rfl

theorem split_cases_of_T_ne_zero (x) (hx : (controlledTensor P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (liftedState P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := exists_attachedState P Z h s x
  rcases attachedState_cases P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [split_left, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [split_right, funext hy]⟩

theorem liftedState_cases (x) (hx : (liftedTensor P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = liftedState P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_liftedState P Z h s x
  rw [T_liftedState] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem T_split_left (a b k' k x) : (liftedTensor P Z h s).T (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (controlledTensor P Z h s).T (split P Z h s (liftedState P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [split_left, T_attachedState, T_liftedState]
  exact Eq.trans (by simp) (congrArg _ (single_true_of_some P Z h s fun _ => rfl).symm)

theorem T_split_right (a b k x) : (liftedTensor P Z h s).T (liftedState P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (controlledTensor P Z h s).T (split P Z h s (liftedState P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [split_right, T_attachedState, T_liftedState]
  exact Eq.trans (by simp) (congrArg _ (single_false_of_none P Z h s fun _ => rfl).symm)

theorem T_eq_T_split (x) : (liftedTensor P Z h s).T x = (controlledTensor P Z h s).T (split P Z h s x) := by
  by_cases h1 : (liftedTensor P Z h s).T x = 0
  · by_contra hNonzero
    rcases split_cases_of_T_ne_zero P Z h s _ fun h2 => hNonzero (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact hNonzero (split_injective P Z h s e ▸ T_split_left P Z h s a b k' k y)
    · exact hNonzero (split_injective P Z h s e ▸ T_split_right P Z h s a b k y)
  · rcases liftedState_cases P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [T_split_left P Z h s a b k' k y, T_split_right P Z h s a b k y]

theorem weight_attachedState (a b k x y) : (controlledTensor P Z h s).UpperStack (attachedState P Z h s a b k x y) =
    (rightBlankBlock H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.toTensor3 h h).wt v) := by
  have h0 : ∀ m, (branchSelector P h m).w0 = 0 := by rintro (_ | _) <;> rfl
  refine (weight_attach _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← weight_toTensor_assemble (rightBlankBlock H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem weight_eq_weight_split (x) (hx : (liftedTensor P Z h s).T x ≠ 0) : (liftedTensor P Z h s).UpperStack x = (controlledTensor P Z h s).UpperStack (split P Z h s x) := by
  refine (upper_stack_attach_copies _ _ _ _ _).trans ?_
  rcases liftedState_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [split_left, weight_attachedState]
    refine (weight_toTensor_assemble (P.liftIndex K ⊞ Z) h s _ _ _ _).trans ?_
    have := weight_toTensor_assemble P h h a b k' y
    simp only [WeightedTensor.UpperStack, add_zero] at this
    simp [H.weight_blank, this]
  · rw [split_right, weight_attachedState]
    refine (weight_toTensor_assemble (P.liftIndex K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem lifted_attached_equivalent : (liftedTensor P Z h s).Reaches (controlledTensor P Z h s) ∧ (controlledTensor P Z h s).Reaches (liftedTensor P Z h s) :=
  degenerates_both_of_injective (split P Z h s) (split_loc P Z h s) (split_injective P Z h s) (T_eq_T_split P Z h s)
    (fun x hx => by rcases split_cases_of_T_ne_zero P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (weight_eq_weight_split P Z h s)

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
