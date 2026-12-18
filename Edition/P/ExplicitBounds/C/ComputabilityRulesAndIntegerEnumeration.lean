/- Reading edition
Develops computability rules twice, in `BasicComputability` and `ComputableOperations`, for
arithmetic, variable iteration, and list operations. The second set adds append, flatMap,
and the integer interval rule. The first set alone has nat subtraction. It also proves
integer encoding formulas and primitive recursiveness of the integer constructors, nat-cast
subtraction, bounded symmetric integer enumeration, and nat power.
-/

import Mathlib.Computability.Partrec
import P.ExplicitBounds.E.ExplicitArithmeticBoundFunctions

namespace ArithBounds.EffectiveBounds.BasicComputability

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id2 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_const2 (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_comp2 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_comp_primrec_two {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_nat_succ2 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_range : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_factorial2 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_comp_primrec_two Primrec.nat_mul (computable_nat_succ2
      (computable_fst Computable.snd)) (computable_snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_nat_add4 : Computable fun a => f a + g a :=
  computable_comp_primrec_two Primrec.nat_add hf hg

@[fun_prop] theorem computable_nat_sub3 : Computable fun a => f a - g a :=
  computable_comp_primrec_two Primrec.nat_sub hf hg

@[fun_prop] theorem computable_nat_mul4 : Computable fun a => f a * g a :=
  computable_comp_primrec_two Primrec.nat_mul hf hg

@[fun_prop] theorem computable_nat_pow4 : Computable fun a => f a ^ g a :=
  computable_comp_primrec_two (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_variable_iterate2 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_list_cons {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_list_length2 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_list_reverse : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_list_foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst Computable.snd))
      (computable_snd Computable.snd)
      (hh.comp ((computable_fst Computable.fst).pair
        ((computable_snd (computable_snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_list_length2 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_list_foldr2 {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_list_foldl (computable_list_reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd Computable.snd).pair
      (computable_fst Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_list_map {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_list_foldr2 hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_list_cons (computable_snd Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_list_nat_sum {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_list_foldr2 hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ArithBounds.EffectiveBounds.BasicComputability

section

namespace ArithBounds.EffectiveBounds.PrimitiveRecursiveBounds

open Encodable
variable {α : Type*} [Primcodable α]

theorem encode_int_of_nat2 (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem encode_neg_succ (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem primrec_int_of_nat : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (encode_int_of_nat2 n).symm)

theorem primrec_int_neg_succ : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (encode_neg_succ n).symm)

theorem primrec_int_sub_of_nat {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (primrec_int_of_nat.comp (Primrec.nat_sub.comp hf hg))
      (primrec_int_neg_succ.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem primrec_integer_interval : Primrec integersInSymmetricInterval :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (primrec_int_sub_of_nat Primrec.snd Primrec.fst))

end ArithBounds.EffectiveBounds.PrimitiveRecursiveBounds

namespace ArithBounds.EffectiveBounds.ComputableOperations

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_comp {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst2 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd2 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_comp_primrec_two2 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_nat_succ : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_range2 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_integer_interval : Computable fun a => PrimitiveRecursiveBounds.integersInSymmetricInterval (f a) :=
  PrimitiveRecursiveBounds.primrec_integer_interval.to_comp.comp hf

@[fun_prop] theorem computable_factorial : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_comp_primrec_two2 Primrec.nat_mul (computable_nat_succ (computable_fst2 Computable.snd))
      (computable_snd2 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_nat_add2 : Computable fun a => f a + g a :=
  computable_comp_primrec_two2 Primrec.nat_add hf hg

@[fun_prop] theorem computable_nat_mul2 : Computable fun a => f a * g a :=
  computable_comp_primrec_two2 Primrec.nat_mul hf hg

@[fun_prop] theorem computable_nat_pow2 : Computable fun a => f a ^ g a :=
  computable_comp_primrec_two2 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_iterate4 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd2 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_list_cons2 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_list_append (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computable_list_length : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_list_reverse2 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_list_foldl2 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst2 Computable.snd))
      (computable_snd2 Computable.snd)
      (hh.comp ((computable_fst2 Computable.fst).pair
        ((computable_snd2 (computable_snd2 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_list_length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_list_foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_list_foldl2 (computable_list_reverse2 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd2 Computable.snd).pair
      (computable_fst2 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_list_map2 {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_list_foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_list_cons2 (computable_snd2 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst2 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_list_flat_map {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computable_list_foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_list_append (hh.comp (Computable.fst.pair (computable_fst2 Computable.snd)))
      (computable_snd2 Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_list_nat_sum2 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_list_foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ArithBounds.EffectiveBounds.ComputableOperations

namespace ArithBounds.EffectiveBounds.PrimitiveRecursiveBounds

open WithZero Module

theorem primrec_nat_pow4 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end ArithBounds.EffectiveBounds.PrimitiveRecursiveBounds

end
