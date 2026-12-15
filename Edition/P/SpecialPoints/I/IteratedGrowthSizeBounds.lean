/- Reading edition
Builds a typeclass framework of monotone size predicates and iterated fast-growing bounds
dominating Ackermann growth, with instances propagating bounds through arithmetic,
determinants, sums, products, casts and real operations.
-/

import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds2.Y
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def PortIndex [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure KernelTestBounds where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class HasSizeBound2 (α : Type*) where
  Condition : α → KernelTestBounds
def Condition {α : Type*} [HasSizeBound2 α] (x : α) : KernelTestBounds := HasSizeBound2.Condition x
def KernelTestBounds.conj2 (S T : KernelTestBounds) : KernelTestBounds := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def KernelTestBounds.top : KernelTestBounds := ⟨fun _ => True, fun _ _ => trivial⟩
def KernelTestBounds.all {ι : Sort*} (T : ι → KernelTestBounds) : KernelTestBounds := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def KernelTestBounds.of_dist_le2 (p : ℕ → Prop) : KernelTestBounds := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class Support2 (S T : KernelTestBounds) : Prop where
  le : ∀ R, S.p R → T.p R
class BoolEq2 (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : BoolEq2 a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class IndexCondition2 (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : IndexCondition2 j := ⟨⟩
instance (i j : ℕ) [IndexCondition2 i] [IndexCondition2 j] : IndexCondition2 (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [IndexCondition2 j] [IndexCondition2 k] [h : BoolEq2 (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class ShiftedBaseIndex (j m : ℕ) : Prop where
  le : j ≤ m
class LeMultiple2 (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [IndexCondition2 j] : IndexCondition2 (Nat.mul n j) := ⟨⟩
instance : ShiftedBaseIndex j j := ⟨le_rfl⟩
instance [h : BoolEq2 (Nat.ble j m) true] : ShiftedBaseIndex j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : ShiftedBaseIndex j m] : ShiftedBaseIndex j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : ShiftedBaseIndex j m] : ShiftedBaseIndex j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : LeMultiple2 i m c] [y : LeMultiple2 j m d] : LeMultiple2 (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : LeMultiple2 j m c] : LeMultiple2 (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : ShiftedBaseIndex j m] : LeMultiple2 j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [IndexCondition2 j] [x : LeMultiple2 j m c] [h : BoolEq2 (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev affineLineGrading (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance Support2.self {S : KernelTestBounds} : Support2 S S := ⟨fun _ => id⟩
instance Support2.toPaired {S T U : KernelTestBounds} [x : Support2 S T] : Support2 (S.conj2 U) T := ⟨fun R s => x.le R s.1⟩
instance Support2.snd {S T U : KernelTestBounds} [x : Support2 S T] : Support2 (U.conj2 S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class FieldInequalityAt (S T : KernelTestBounds) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (PortIndex k R)
class Control (S T : KernelTestBounds) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (PortIndex k R)
inductive ExponentVector {β : Type*} (S : KernelTestBounds) (k : ℕ) (F : β → KernelTestBounds) (P : β → Prop) : Prop
  | intro (c : β) [b : FieldInequalityAt S (F c) k] (h : P c)

variable {S T U V : KernelTestBounds} {i j k a b R R' : ℕ} {α β : Type*}
theorem port_index_add2 (i j R : ℕ) : PortIndex (i + j) R = PortIndex i (PortIndex j R) := Function.iterate_add_apply _ _ _ _
theorem le_ack_iterate2 (k R : ℕ) : R ≤ PortIndex k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem monotone_A (h : j ≤ k) (h' : R ≤ R') : PortIndex j R ≤ PortIndex k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (port_index_add2 d j R' ▸ le_ack_iterate2 d _)
theorem hundred_le_lam (M : ℕ) : (M + 2) ^ (M + 2) ≤ PortIndex 1 M ∧ 250 ≤ PortIndex 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem Control.of_imp2 (h : ∀ R, T.p R → U.p R) [x : Control S T i] : Control S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem Control.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : Control S T i] : Control S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((hundred_le_lam _).1.trans_eq (port_index_add2 1 i R).symm)⟩
instance (priority := 50) FieldInequalityAt.of_dist_le2 [BoolEq2 (Nat.ble k k) true] [x : Control S T j] [Le j k] : FieldInequalityAt S T k := ⟨fun R s => T.mono (x.le R s) (monotone_A Le.le le_rfl)⟩
instance (priority := 100) Control.pairSub [x : FieldInequalityAt U T i] [y : Control S U j] : Control S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (port_index_add2 i j R).ge⟩
instance (priority := 2000) Control.self [x : Support2 S T] : Control S T 0 := ⟨x.le⟩
instance Control.top : Control S .top 0 := ⟨fun _ _ => trivial⟩
instance Control.conj2 [x : Control S T i] [y : Control S U j] : Control S (T.conj2 U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (monotone_A (i.le_add_right j) le_rfl), U.mono (y.le R s) (monotone_A (j.le_add_left i) le_rfl)⟩⟩
theorem Control.combine_pow_bound2 (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [Control S T i] [Control S U j] : Control S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.conj2 U) fun R s => h R s.1 s.2
theorem FieldInequalityAt.mono (x : FieldInequalityAt S T j) (h : j ≤ k) : FieldInequalityAt S T k := ⟨fun R s => T.mono (x.le R s) (monotone_A h le_rfl)⟩
instance (priority := 40) FieldInequalityAt.instScale [BoolEq2 (Nat.ble a a) true] [x : Control S T j] [Le j (Nat.mul a k)] : FieldInequalityAt S T (Nat.mul a k) :=
  FieldInequalityAt.mono ⟨x.le⟩ Le.le
class Ext (S U T V : KernelTestBounds) : Prop where
  rowSchedule : ∀ {i}, Control S U i → Control T V i
instance : Ext S U S U := ⟨id⟩
instance {W : KernelTestBounds} [e : Ext S U T V] : Ext S U (W.conj2 T) (W.conj2 V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (le_ack_iterate2 _ R), (e.rowSchedule x).le R s.2⟩⟩⟩

namespace ExponentVector
variable {F : β → KernelTestBounds} {P Q : β → Prop}
theorem ex (h : ExponentVector S k F P) : ∃ c, FieldInequalityAt S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem to_combined_input (h : ExponentVector S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : ExponentVector S k F P) (f : ∀ c, P c → [FieldInequalityAt S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem imp_of_const (h : ExponentVector T i F P) (f : ∀ c, P c → Q c) [Control S T j] [Le (Nat.add i j) k] : ExponentVector S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := FieldInequalityAt.mono ⟨(Control.pairSub (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : ExponentVector S j F P) [Le j k] : ExponentVector S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := FieldInequalityAt.mono (j := j) inferInstance Le.le) h
theorem lift (h : ExponentVector V j F P) (x : Control S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : ExponentVector T k F P := have := e.rowSchedule x; h.imp_of_const fun _ h => h
theorem imp' (h : ExponentVector S k F P) (f : ∀ c, P c → [FieldInequalityAt S (F c) k] → Q c) : ExponentVector S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : ExponentVector S k F P) : β := h.ex.choose
theorem choose_spec2 (h : ExponentVector S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : ExponentVector T i F P) : FieldInequalityAt T (F h.choose) i := h.ex.choose_spec.1
theorem of_dist_le2 (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (PortIndex k R) ∧ P c) : ExponentVector S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (monotone_A le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem outputMatrix (h : ExponentVector S k F P) (s : S.p R) : ∃ c, (F c).p (PortIndex k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end ExponentVector
end

variable {S T U V : KernelTestBounds} {i j k a b R R' : ℕ} {α β : Type*}
instance : HasSizeBound2 ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : HasSizeBound2 ℤ := ⟨fun a => Condition a.natAbs⟩
instance : HasSizeBound2 ℚ := ⟨fun a => (Condition a.num).conj2 (Condition a.den)⟩
instance : HasSizeBound2 ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : HasSizeBound2 (Fin n) := ⟨fun _ => .top⟩
instance [HasSizeBound2 β] : HasSizeBound2 (α → β) := ⟨fun f => .all fun i => Condition (f i)⟩
instance {α' : Type*} [HasSizeBound2 β] : HasSizeBound2 (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => Condition (f i j)⟩
instance [HasSizeBound2 α] [HasSizeBound2 β] : HasSizeBound2 (α × β) := ⟨fun x => (Condition x.1).conj2 (Condition x.2)⟩
instance [HasSizeBound2 α] : HasSizeBound2 (Finset α) := ⟨fun s => (Condition s.card).conj2 (.all fun x : s => Condition x.1)⟩
def Lower (x : ℝ) : KernelTestBounds := Condition x⁻¹
theorem scale2 (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem pow_le_add_two_pow_add_two2 (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def StructuralData (s : Finset α) (f : α → ℕ) : KernelTestBounds := (Condition s.card).conj2 (.all fun x : s => Condition (f x))
variable [Sc]
namespace Control
instance (priority := 1500) of_nat2 [h : BoolEq2 (Nat.ble a (Nat.pow 2 250)) true] : Control S (Condition a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (pow_le_add_two_pow_add_two2 (a := 2) (by omega) (hundred_le_lam R).2)).trans ((hundred_le_lam _).1.trans_eq (port_index_add2 1 1 R).symm)⟩
section
variable [Control S (Condition a) i]
instance natSucc2 : Control S (Condition a.succ) (Nat.add 1 i) := up (T := Condition a) fun R h => (Nat.succ_le_succ h).trans (scale2 R).2.2
instance sub2 : Control S (Condition (a - b)) i := of_imp2 (T := Condition a) fun _ h => (Nat.sub_le a b).trans h
instance isBetweenAt_of_affine : Control S (Condition (a / b)) i := of_imp2 (T := Condition a) fun _ h => (Nat.div_le_self a b).trans h
instance branchSelector : Control S (Condition a.factorial) (Nat.add 1 i) := up (T := Condition a) fun _ h => (Nat.factorial_le_pow a).trans (pow_le_add_two_pow_add_two2 (le_add_right h) h)
instance natChoose : Control S (Condition (a.choose b)) (Nat.add 1 i) := up (T := Condition a) fun _ h => (Nat.choose_le_two_pow a b).trans (pow_le_add_two_pow_add_two2 (by omega) h)
instance finsetRange : Control S (Condition (range a)) i := of_imp2 (T := Condition a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance cardFin : Control S (Condition (Fintype.card (Fin a))) i := of_imp2 (T := Condition a) fun _ h => (Fintype.card_fin a).trans_le h
instance natCastInt : Control S (Condition (a : ℤ)) i := of_imp2 (T := Condition a) fun _ h => h
instance natCastReal3 : Control S (Condition (a : ℝ)) i := of_imp2 (T := Condition a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance progression2 [a.AtLeastTwo] : Control S (Condition (no_index (OfNat.ofNat a : ℝ))) i := natCastReal3
variable [Control S (Condition b) j]
instance add : Control S (Condition (a + b)) (Nat.add 1 (Nat.add i j)) := combine_pow_bound2 (T := Condition a) (U := Condition b) fun R h h' => (Nat.add_le_add h h').trans (scale2 R).1
instance mul : Control S (Condition (a * b)) (Nat.add 1 (Nat.add i j)) := combine_pow_bound2 (T := Condition a) (U := Condition b) fun R h h' => (Nat.mul_le_mul h h').trans (scale2 R).2.1
instance pow : Control S (Condition (a ^ b)) (Nat.add 1 (Nat.add i j)) := combine_pow_bound2 (T := Condition a) (U := Condition b) fun _ h => pow_le_add_two_pow_add_two2 (le_add_right h)
instance hMax2 : Control S (Condition (max a b)) (Nat.add i j) := of_imp2 (T := (Condition a).conj2 (Condition b)) fun _ h => max_le h.1 h.2
instance natLcm : Control S (Condition (a.lcm b)) (Nat.add 1 (Nat.add i j)) := isBetweenAt_of_affine
instance ite5 {c : Prop} [Decidable c] : Control S (Condition (if c then a else b)) (Nat.add i j) :=
  of_imp2 (T := (Condition a).conj2 (Condition b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance intNatAbs {z : ℤ} [x : Control S (Condition z) i] : Control S (Condition z.natAbs) i := x
instance intToNat {z : ℤ} [Control S (Condition z) i] : Control S (Condition z.toNat) i := of_imp2 (T := Condition z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance intNeg {z : ℤ} [Control S (Condition z) i] : Control S (Condition (-z)) i := of_imp2 (T := Condition z) fun _ h => z.natAbs_neg.trans_le h
instance intAbs2 {z : ℤ} [Control S (Condition z) i] : Control S (Condition |z|) i := of_imp2 (T := Condition z) fun _ h => z.natAbs_abs.trans_le h
instance intAddOfNatAbsAdd2 {z w : ℤ} [Control S (Condition (z.natAbs + w.natAbs)) i] : Control S (Condition (z + w)) i :=
  of_imp2 (T := Condition (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance intMulOfNatAbsMul2 {z w : ℤ} [Control S (Condition (z.natAbs * w.natAbs)) i] : Control S (Condition (z * w)) i :=
  of_imp2 (T := Condition (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance intPowOfNatAbsPow2 {z : ℤ} [Control S (Condition (z.natAbs ^ a)) i] : Control S (Condition (z ^ a)) i := of_imp2 (T := Condition (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [Control S (Condition a) i] [Control S (Condition M) j] : Control S (Condition M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : Control S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    combine_pow_bound2 (T := Condition a) (U := Condition M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (pow_le_add_two_pow_add_two2 (le_add_right h) h))
        (pow_le_add_two_pow_add_two2 (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (scale2 R).2.1
instance den {q : ℚ} [Control S (Condition q) i] : Control S (Condition q.den) i := of_imp2 (T := Condition q) fun _ h => h.2
instance ratNum {q : ℚ} [Control S (Condition q) i] : Control S (Condition q.num) i := of_imp2 (T := Condition q) fun _ h => h.1
instance card [HasSizeBound2 α] {s : Finset α} [Control S (Condition s) i] : Control S (Condition s.card) i := of_imp2 (T := Condition s) fun _ h => h.1
instance (priority := 60) instApply [HasSizeBound2 β] {f : α → β} {x : α} [Control S (Condition f) i] : Control S (Condition (f x)) i := of_imp2 (T := Condition f) fun _ h => h x
instance (priority := 60) instMatrixApply {α' : Type*} [HasSizeBound2 β] {f : Matrix α α' β} {x y} [Control S (Condition f) i] : Control S (Condition (f x y)) i :=
  of_imp2 (T := Condition f) fun _ h => h x y
instance pair2 [HasSizeBound2 α] [HasSizeBound2 β] {x : α} {y : β} [Control S (Condition x) i] [Control S (Condition y) j] : Control S (Condition (x, y)) (Nat.add i j) := Control.conj2
instance toPaired [HasSizeBound2 α] [HasSizeBound2 β] {x : α × β} [Control S (Condition x) i] : Control S (Condition x.1) i := of_imp2 (T := Condition x) fun _ h => h.1
instance snd [HasSizeBound2 α] [HasSizeBound2 β] {x : α × β} [Control S (Condition x) i] : Control S (Condition x.2) i := of_imp2 (T := Condition x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance gradedFamilyOfFinset2 [HasSizeBound2 α] [x : Control S (Condition s) i] [y : ∀ z, Control (S.conj2 (Condition z)) (Condition (f z)) j] : Control S (StructuralData s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (monotone_A (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (le_ack_iterate2 i R), (x.le R h).2 z⟩).trans (port_index_add2 j i R).ge⟩⟩
instance gradedFamilyOfFintype [Fintype α] [x : Control S (Condition (Fintype.card α)) i] [y : ∀ z, Control S (Condition (f z)) j] : Control S (StructuralData s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (monotone_A (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (monotone_A (j.le_add_right i) le_rfl)⟩⟩
section
variable [Control S (StructuralData s f) i]
instance sum2 : Control S (Condition (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := StructuralData s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (scale2 R).2.1)
instance abelianProd : Control S (Condition (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := StructuralData s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (pow_le_add_two_pow_add_two2 (by omega) h.1)
omit [Control S (StructuralData s f) i] in
instance intSumOfSumNatAbs2 {g : α → ℤ} [Control S (Condition (∑ x ∈ s, (g x).natAbs)) j] : Control S (Condition (∑ x ∈ s, g x)) j :=
  of_imp2 (T := Condition (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance finsetSup : Control S (Condition (s.sup f)) i := of_imp2 (T := StructuralData s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance hrZeroCond : Control S (Condition (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance realOne2 : Control S (Condition (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ natCastReal3
instance exists_rightInverse [h : Control S (Lower x) i] : Control S (Condition x⁻¹) i := h
instance lowerNatCastReal2 : Control S (Lower (a : ℝ)) 2 := of_imp2 (T := Condition (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance lowerOfNat2 [a.AtLeastTwo] : Control S (Lower (no_index (OfNat.ofNat a))) 2 := lowerNatCastReal2
instance lowerOne : Control S (Lower 1) 2 := Nat.cast_one (R := ℝ) ▸ lowerNatCastReal2
section
variable [h : Control S (Condition x) i]
instance lowerInv3 : Control S (Lower x⁻¹) i := (congrArg (Control S · i) (congrArg Condition (inv_inv x))).mpr h
instance realNeg : Control S (Condition (-x)) i := of_imp2 (T := Condition x) fun _ h => (abs_neg x).trans_le h
instance realAbs : Control S (Condition |x|) i := of_imp2 (T := Condition x) fun _ h => (abs_abs x).trans_le h
instance natCeil2 : Control S (Condition ⌈x⌉₊) i := of_imp2 (T := Condition x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance natFloor2 : Control S (Condition ⌊x⌋₊) i := of_imp2 (T := Condition ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance realPowNat2 [Control S (Condition b) j] : Control S (Condition (x ^ b)) (Nat.add 1 (Nat.add i j)) := combine_pow_bound2 (T := Condition x) (U := Condition b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast pow_le_add_two_pow_add_two2 (by omega) h'))
instance exp : Control S (Condition (Real.exp x)) (Nat.add 1 i) := up (T := Condition x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast pow_le_add_two_pow_add_two2 (by omega) le_rfl))
instance lowerExp2 : Control S (Lower (Real.exp x)) (Nat.add 1 i) := (congrArg (Control S · _) (congrArg Condition (Real.exp_neg x))).mp exp
variable [Control S (Condition y) j]
instance realAdd : Control S (Condition (x + y)) (Nat.add 1 (Nat.add i j)) := combine_pow_bound2 (T := Condition x) (U := Condition y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (scale2 R).1))
instance realMul2 : Control S (Condition (x * y)) (Nat.add 1 (Nat.add i j)) := combine_pow_bound2 (T := Condition x) (U := Condition y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (scale2 R).2.1))
instance realSub : Control S (Condition (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ realAdd
instance realMax : Control S (Condition (max x y)) (Nat.add i j) := of_imp2 (T := (Condition x).conj2 (Condition y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance realMin : Control S (Condition (min x y)) (Nat.add i j) := of_imp2 (T := (Condition x).conj2 (Condition y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance realDiv2 [Control S (Condition x) i] [Control S (Lower y) j] : Control S (Condition (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ realMul2
variable [Control S (Lower x) i]
instance lowerPowNat2 [Control S (Condition b) j] : Control S (Lower (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (Control S · _) (congrArg Condition (inv_pow x b))).mp realPowNat2
instance lowerMul2 [Control S (Lower y) j] : Control S (Lower (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (Control S · _) (congrArg Condition (mul_inv x y))).mpr realMul2
instance lowerDiv [Control S (Condition y) j] : Control S (Lower (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ lowerMul2
instance lowerMin2 [Control S (Lower y) j] : Control S (Lower (min x y)) (Nat.add i j) :=
  of_imp2 (T := (Lower x).conj2 (Lower y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end Control

example (f : ℕ → ℕ) [∀ d, FieldInequalityAt (Condition d) (Condition (f d)) (affineLineGrading 3)] (x : ℝ) [FieldInequalityAt (Condition a) (Lower x) (affineLineGrading 2)] :
    FieldInequalityAt ((Condition a).conj2 (Condition b)) (Condition (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (affineLineGrading 4) := inferInstance
theorem exists_common_threshold_and {P Q : ℕ → Prop} (x : ExponentVector S i Condition fun c => ∀ d ≥ c, P d) (y : ExponentVector S j Condition fun c => ∀ d ≥ c, Q d) :
    ExponentVector S (Nat.mul 50 (Nat.add (affineLineGrading 1) (Nat.add i j))) Condition fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : ExponentVector S i Condition fun c => ∀ d ≥ c, P d) : ExponentVector S (Nat.mul 2500 (Nat.add (affineLineGrading 2) i)) Condition fun c => ∀ d ≥ c, P d :=
  (exists_common_threshold_and x x).imp_of_const fun _ h d e => (h d e).1
theorem FieldInequalityAt.logDetDefect (h : a ≤ b) : FieldInequalityAt (Condition b) (Condition a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : ExponentVector S (affineLineGrading 3) Condition fun c => ∀ d ≥ c, P d) : ExponentVector S (affineLineGrading 4) Condition fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact exists_common_threshold_and x (exists_common_threshold_and y x))

end PureShimuraBounds2.Y
