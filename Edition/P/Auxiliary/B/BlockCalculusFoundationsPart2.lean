/- Reading edition
Defines label spaces, four-sided cell indices, weighted blocks and their conversion to
weighted tensors, a restriction relation via rational transfer matrices, and block sums,
proving restriction implies reachability and sums commute and associate.
-/

module

public import P.Auxiliary.L.LocalFactorizationAndReachabilityPart2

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
  simp [Fintype.prod_option, equiv_reindex, mul_assoc]

@[reducible] def weightedColumnBlocks (O Z K : Type) (X : L → Type) : CellSide L → Type := CellSide.rec O Z K X

def assemble2 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, weightedColumnBlocks O Z K X v :=
  CellSide.rec a b k x

def indeterminateValues2 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, weightedColumnBlocks O Z K X v where
  toFun p := assemble2 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (auxiliaryBlockCompatibility l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem exists_assemble_eq {O Z K : Type} {X : L → Type} (x : ∀ v, weightedColumnBlocks O Z K X v) :
    ∃ a b k y, x = assemble2 a b k y :=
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
  simp [WeightedTensor.UpperStack, CellSide.sum_eq, CellSide.assemble2]

theorem weight_toTensor_blank (A : Condition H K) (h s : ℝ) (a b k) :
    (A.toTensor3 h s).UpperStack (CellSide.assemble2 a b k H.blank) = A.w a := by
  simp [weight_toTensor_assemble, H.weight_blank]

def RatRestricts (A B : Condition H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem RatRestricts.commutant_bound_of_pow_sub (hr : A.RatRestricts B) (h s : ℝ) : (A.toTensor3 h s).Reaches (B.toTensor3 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : CellSide H.L) (x : ∀ v, CellSide.weightedColumnBlocks A.O A.Z K H.X v) (x' : ∀ v, CellSide.weightedColumnBlocks B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .auxiliaryBlockCompatibility l => if x (.auxiliaryBlockCompatibility l) = x' (.auxiliaryBlockCompatibility l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (CellSide.assemble2 a b k y) (CellSide.assemble2 a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [CellSide.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (forwardStep_of_local_factors (H.stageFactor h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := CellSide.exists_assemble_eq x
    let _ : ∀ v, Fintype (CellSide.weightedColumnBlocks B.O B.Z K H.X v) := (B.toTensor3 h s).coordinateInstance
    have hl : ∀ p, CellSide.indeterminateValues2 B.O B.Z K H.X p = CellSide.assemble2 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (CellSide.indeterminateValues2 B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, CellSide.assemble2]
  · intro x x' _ hNonzero
    obtain ⟨a, b, k, y, rfl⟩ := CellSide.exists_assemble_eq x
    obtain ⟨a', b', k', y', rfl⟩ := CellSide.exists_assemble_eq x'
    rw [hM] at hNonzero
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at hNonzero with hk
      exacts [⟨hk, hNonzero⟩, absurd rfl hNonzero]
    rw [weight_toTensor_assemble, weight_toTensor_assemble]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem RatRestricts.of_maps (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.RatRestricts B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' hNonzero => ?_⟩
  obtain rfl : f a = a' := by simpa using hNonzero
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
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') hNonzero <;> simp [I] at hNonzero ⊢
    · exact hw a a' hNonzero
    · simp [hNonzero]

omit [Fintype K] in
theorem add_comm_restricts (A B : Condition H K) : (A ⊞ B).RatRestricts (B ⊞ A) :=
  RatRestricts.of_maps Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem add_assoc_restricts (A B C : Condition H K) : ((A ⊞ B) ⊞ C).RatRestricts (A ⊞ B ⊞ C) :=
  RatRestricts.of_maps (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem add_assoc_symm_restricts (A B C : Condition H K) : (A ⊞ B ⊞ C).RatRestricts ((A ⊞ B) ⊞ C) :=
  RatRestricts.of_maps (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem ratRestricts_trans (A B : Condition H K) : A.RatRestricts (A ⊞ B) :=
  RatRestricts.of_maps Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
