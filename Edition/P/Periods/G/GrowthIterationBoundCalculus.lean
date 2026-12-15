/- Reading edition
Develops iteration bounds for arithmetic operations, finite sums, and compositions, proves
the jump preserves the growth condition, and counts total lengths of bounded integer
lists.
-/

import P.Periods.D.DoubleJumpBoundSpecification

namespace PeriodLatticeRealization.Closed2

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem Good.le (h : Good H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem Good.iterate_mono10 (h : Good H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class IterateBound (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : Good H → x ≤ H^[i] s

structure ImportedBelow (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : IterateBound H s val i

attribute [instance] ImportedBelow.level

namespace IterateBound

theorem mono35 (h : IterateBound H s x i) (o : i ≤ j) : IterateBound H s x j := ⟨fun g => (h.le g).trans (g.iterate_mono10 o s)⟩

theorem base_proof (h : x ≤ s) : IterateBound H s x 0 := ⟨fun _ => h⟩

theorem exists_power_series_correction [a : IterateBound H s x i] [b : IterateBound H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    IterateBound H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.mono35 (le_max_left i j)).le g) ((b.mono35 (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem sq_le_self_pow (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [IterateBound H s x i] [IterateBound H s y j] : IterateBound H s (no_index (x + y)) (max i j + 1) :=
  exists_power_series_correction (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (sq_le_self_pow t)

instance mul [IterateBound H s x i] [IterateBound H s y j] : IterateBound H s (x * y) (max i j + 1) :=
  exists_power_series_correction fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (sq_le_self_pow t)

instance pow [IterateBound H s x i] [IterateBound H s y j] : IterateBound H s (x ^ y) (max i j + 1) :=
  exists_power_series_correction (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance factorial2 [IterateBound H s x i] : IterateBound H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem of_le_ten_thousand (h : x ≤ 10 ^ 4) : IterateBound H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((sq_le_self_pow s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : IterateBound H s 0 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 1 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 2 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 3 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 4 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 5 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 8 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 9 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 10 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 16 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 32 2 := of_le_ten_thousand (by decide)
instance : IterateBound H s 48 2 := of_le_ten_thousand (by decide)

instance sum2 {f : ℕ → ℕ} [a : IterateBound H s x i] [b : ∀ g : ImportedBelow H s i, IterateBound H s (f g.val) j] :
    IterateBound H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : IterateBound H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance list_sum {f : ℕ → ℕ} [IterateBound H s x i] [∀ g : ImportedBelow H s i, IterateBound H s (f g.val) j] :
    IterateBound H s ((List.range x).map f).sum (max i j + 1) := sum2

theorem iterateBound_add (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → IterateBound H s y j → IterateBound H t y 0) → IterateBound H t x c) :
    IterateBound H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => base_proof ((a.mono35 o).le g)).le g⟩

variable [a : IterateBound H s x i] [b : IterateBound H s y j] [c : IterateBound H s z k] [d : IterateBound H s u l] [e : IterateBound H s v m]
  [f : IterateBound H s w n] {r q : ℕ}

variable (x)

include a in
theorem hTransport2 (h : ∀ t [IterateBound H t x 0], IterateBound H t r q) : IterateBound H s r (i + q) :=
  iterateBound_add q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [IterateBound H t x 0] [IterateBound H t y 0], IterateBound H t r q) : IterateBound H s r (max i j + q) :=
  iterateBound_add q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [IterateBound H t x 0] [IterateBound H t y 0] [IterateBound H t z 0], IterateBound H t r q) :
    IterateBound H s r (max i (max j k) + q) :=
  iterateBound_add q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem lift_four (h : ∀ t [IterateBound H t x 0] [IterateBound H t y 0] [IterateBound H t z 0] [IterateBound H t u 0], IterateBound H t r q) :
    IterateBound H s r (max i (max j (max k l)) + q) :=
  iterateBound_add q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem lift_five (h : ∀ t [IterateBound H t x 0] [IterateBound H t y 0] [IterateBound H t z 0] [IterateBound H t u 0] [IterateBound H t v 0], IterateBound H t r q) :
    IterateBound H s r (max i (max j (max k (max l m))) + q) := iterateBound_add q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem lift_six (h : ∀ t [IterateBound H t x 0] [IterateBound H t y 0] [IterateBound H t z 0] [IterateBound H t u 0] [IterateBound H t v 0] [IterateBound H t w 0],
    IterateBound H t r q) : IterateBound H s r (max i (max j (max k (max l (max m n)))) + q) := iterateBound_add q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end IterateBound

theorem IterateBound.le_jump (g : Good H) (h : IterateBound H s x i) (o : IterateBound H s i j) (p : j ≤ 99) : x ≤ jump2 H s :=
  (h.le g).trans (g.iterate_mono10 ((o.mono35 p).le g) s)

theorem Good.le_jump (g : Good H) (b : ℕ) : H b ≤ jump2 H b :=
  IterateBound.le_jump (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem Good.jump2 (g : Good H) : Good (jump2 H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.iterate_mono10 (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.le_jump b)⟩

theorem IterateBound.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class BoundedBy (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) IterateBound.value2 {C : ℕ → ℕ → ℕ} [h : BoundedBy H C] [IterateBound H s x i] [IterateBound H s y j] :
    IterateBound H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((IterateBound.add (x := x) (y := y)).le g))⟩

abbrev BoundedEstimate (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := BoundedBy H fun k => Bound3.bound (e k)

instance {e : ℕ → ℕ} [h : BoundedEstimate H fun _ => e] [a : IterateBound H s x i] : IterateBound H s (Bound3.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem sum_lengths_bounded_integer_lists (b k : ℕ) : ((boundedIntLists b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (boundedIntLists b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ boundedIntLists b k, l.length = k := by
    unfold boundedIntLists
    induction k with
    | zero => simp
    | succ k o =>
      have e : (AbelianVarietyArithmetic.ThetaCompatible.symmetricIntRange b).length = 2 * b + 1 := by simp [AbelianVarietyArithmetic.ThetaCompatible.symmetricIntRange]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem BoundedBy.bound {e : ℕ → ℕ → ℕ} [BoundedBy H e] (g : Good H) : BoundedEstimate (jump2 H) e :=
  ⟨fun k n => by
    have a : IterateBound H (k + n) n 0 := .base_proof le_add_self
    refine (IterateBound.iterate (P := fun j b => IterateBound H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).le_jump g
      inferInstance (by decide)
    have : IterateBound H (k + n) k j := (IterateBound.base_proof le_self_add).mono35 j.zero_le
    exact max_self j ▸ IterateBound.lift₂ b k fun _ => by
      unfold Bound3.exists_power_series_correction
      exact .mono35 inferInstance (by decide)⟩

end PeriodLatticeRealization.Closed2
