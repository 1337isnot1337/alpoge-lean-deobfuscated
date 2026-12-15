/- Reading edition
Defines labeled alphabets, four-sided cell indices and blocks with their associated
weighted tensors, and shows the restriction relation is compatible with direct sums,
including commutativity and associativity.
-/

module

public import P.Auxiliary.L.LocalDegenerationCriteria

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus
open Flat (halfSupportIntegral)

structure LabelSpace : Type 1 where
  L : Type
  X : L → Type
  [instFintypeL : Fintype L]
  [instDecidableEqL : DecidableEq L]
  [coordinateInstance : ∀ l, Fintype (X l)]
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  weight_blank : ∀ l, wt l (blank l) = 0

attribute [instance] LabelSpace.instFintypeL LabelSpace.instDecidableEqL LabelSpace.coordinateInstance

inductive CellSide (L : Type) : Type
  | o | z | t
  | auxiliaryBlockCompatibility (l : L)
  deriving DecidableEq

namespace CellSide
variable {L : Type}

def equiv_reindex (L : Type) : Option (Option (Option L)) ≃ CellSide L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => auxiliaryBlockCompatibility l
  invFun | o => none | z => some none | t => some (some none) | auxiliaryBlockCompatibility l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (CellSide L) := Fintype.ofEquiv _ (equiv_reindex L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : CellSide L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (auxiliaryBlockCompatibility l) := by
  rw [← (equiv_reindex L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def weightedColumnBlocks (O Z K : Type) (X : L → Type) : CellSide L → Type := CellSide.rec O Z K X

def assemble2 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, weightedColumnBlocks O Z K X v :=
  CellSide.rec a b k x

def indeterminateValues2 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, weightedColumnBlocks O Z K X v where
  toFun p := assemble2 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (auxiliaryBlockCompatibility l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem exists_assemble_eq {O Z K : Type} {X : L → Type} (x : ∀ v, weightedColumnBlocks O Z K X v) : ∃ a b k y, x = assemble2 a b k y :=
  ⟨_, _, _, _, ((indeterminateValues2 O Z K X).right_inv x).symm⟩

end CellSide

def LabelSpace.stageFactor (H : LabelSpace) (h s : ℝ) : CellSide H.L → EuclideanPlane := CellSide.rec 0 !₂[0, h] !₂[0, s] H.d

structure Condition (H : LabelSpace) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [instFintypeO : Fintype O]
  [instFintypeZ : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] Condition.instFintypeO Condition.instFintypeZ

namespace Condition
variable {H : LabelSpace} {K : Type} [Fintype K]

@[reducible] def toTensor3 (A : Condition H K) (h s : ℝ) : WeightedTensor where
  V := CellSide H.L
  X := CellSide.weightedColumnBlocks A.O A.Z K H.X
  coordinateInstance := CellSide.rec A.instFintypeO A.instFintypeZ inferInstance H.coordinateInstance
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.auxiliaryBlockCompatibility l)
  y := H.stageFactor h s
  wt := CellSide.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  w0 := 0

variable {A B C : Condition H K} {h s G : ℝ}

theorem weight_toTensor_assemble (A : Condition H K) (h s : ℝ) (a b k x) :
    (A.toTensor3 h s).UpperStack (CellSide.assemble2 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.toTensor3 h s).UpperStack (CellSide.assemble2 a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (CellSide.sum_eq _)
  simpa using this

theorem weight_toTensor_blank (A : Condition H K) (h s : ℝ) (a b k) : (A.toTensor3 h s).UpperStack (CellSide.assemble2 a b k H.blank) = A.w a := by
  simp [weight_toTensor_assemble, H.weight_blank]

def RatRestricts (A B : Condition H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem RatRestricts.commutant_bound_of_pow_sub (hr : A.RatRestricts B) (h s : ℝ) : (A.toTensor3 h s).Reaches (B.toTensor3 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : CellSide H.L → (∀ v, (A.toTensor3 h s).X v) → (∀ v, (B.toTensor3 h s).X v) → ℚ := fun v x x' =>
    CellSide.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.auxiliaryBlockCompatibility l) = x (.auxiliaryBlockCompatibility l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (CellSide.assemble2 a b k x) (CellSide.assemble2 a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [CellSide.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine WeightedTensor.ForwardStep.commutant_bound_of_pow_sub (forwardStep_of_local_factors (H.stageFactor h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.auxiliaryBlockCompatibility l) rfl, e' (.auxiliaryBlockCompatibility l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := CellSide.exists_assemble_eq x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (CellSide.indeterminateValues2 B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (CellSide.assemble2 a b k x) (CellSide.assemble2 a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := CellSide.exists_assemble_eq x
    obtain ⟨a', b', k', x', rfl⟩ := CellSide.exists_assemble_eq x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [weight_toTensor_assemble, weight_toTensor_assemble]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem RatRestricts.of_maps (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.RatRestricts B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : Condition H K) : Condition H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => Condition.add

omit [Fintype K] in
theorem RatRestricts.add_right2 (hr : A.RatRestricts B) (C : Condition H K) : (A ⊞ C).RatRestricts (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem add_comm_restricts (A B : Condition H K) : (A ⊞ B).RatRestricts (B ⊞ A) :=
  .of_maps Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem add_assoc_restricts (A B C : Condition H K) : ((A ⊞ B) ⊞ C).RatRestricts (A ⊞ B ⊞ C) :=
  .of_maps (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem add_assoc_symm_restricts (A B C : Condition H K) : (A ⊞ B ⊞ C).RatRestricts ((A ⊞ B) ⊞ C) :=
  .of_maps (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem ratRestricts_trans (A B : Condition H K) : A.RatRestricts (A ⊞ B) := .of_maps .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
