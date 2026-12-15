/- Reading edition
Defines additive and multiplicative size functions on commutative rings and bounds the
size of sums, products, powers, conditionals, determinants, adjugates, Cramer solutions
and matrix-vector products by iterates of a growth function.
-/

module
public import P.Arithmetic.G.GrowthIterateCardinalityBounds

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta

structure RingSize2 (R : Type*) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  size_one : size 1 = 0
  bounded_neg3 : ∀ x, size (-x) = size x
  bounded_mul5 : ∀ x y, size (x * y) ≤ size x + size y
  bounded_add3 : ∀ x y, size (x + y) ≤ size x + size y + 1

namespace RingSize2

attribute [simp] size_zero size_one bounded_neg3

variable {R : Type*} [CommRing R] (ν : RingSize2 R)

section Linear
variable {α : Type*} {a c n : ℕ} {x y : R}

theorem size_sub_le (x y : R) : ν.size (x - y) ≤ ν.size x + ν.size y + 1 := by
  rw [sub_eq_add_neg]
  simpa using ν.bounded_add3 x (-y)

theorem size_natCast_le (n : ℕ) : ν.size (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have := ν.bounded_add3 (n : R) 1
    simp only [size_one] at this
    omega

theorem size_pow_le_mul (x : R) (n : ℕ) : ν.size (x ^ n) ≤ n * ν.size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ν.bounded_mul5 (x ^ n) x
    rw [Nat.succ_mul]
    omega

theorem size_sum_le_card_mul_add_one {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∑ l ∈ s, u l) ≤ s.card * (a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.bounded_add3 (u l) (∑ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem size_prod_le_card_mul {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∏ l ∈ s, u l) ≤ s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.bounded_mul5 (u l) (∏ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem size_det_le [Fintype α] [DecidableEq α] {M : Matrix α α R} (hM : ∀ k l, ν.size (M k l) ≤ a) :
    ν.size M.det ≤ (Fintype.card α).factorial * (Fintype.card α * a + 1) := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  refine ν.size_sum_le_card_mul_add_one fun σ _ => ?_
  have hs : ν.size ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ν.size (∏ k, M (σ k) k) ≤ Fintype.card α * a := by
    simpa using ν.size_prod_le_card_mul (s := Finset.univ) fun k _ => hM (σ k) k
  have := ν.bounded_mul5 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) (∏ k, M (σ k) k)
  omega

end Linear

section Level
variable {G : ℕ → ℕ} (hG : Good G) {i b n : ℕ} {x y : R} {α β : Type*}
include hG

theorem size_zero_le_iterate : ν.size 0 ≤ G^[i] b := by
  rw [size_zero]
  exact (Nat.zero_le b).trans (hG.le_growth_iterate i b)

theorem one_le_bound3 : ν.size 1 ≤ G^[i] b := by
  rw [size_one]
  exact (Nat.zero_le b).trans (hG.le_growth_iterate i b)

theorem size_neg_le_iterate (hx : ν.size x ≤ G^[i] b) : ν.size (-x) ≤ G^[i] b := by
  rw [bounded_neg3]
  exact hG.up hx le_rfl

theorem val_add_le (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x + y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.bounded_add3 x y
  nlinarith

theorem scheme_sub_le_sum_pair (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x - y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.size_sub_le x y
  nlinarith

theorem val_prod_le_add (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x * y) ≤ G^[i + 1] b := by
  exact (ν.bounded_mul5 x y).trans (hG.val_add_le hx hy)

theorem twice_pow_le (hx : ν.size x ≤ G^[i] b) (hn : n ≤ G^[i] b) : ν.size (x ^ n) ≤ G^[i + 1] b := by
  exact (ν.size_pow_le_mul x n).trans (hG.val_prod_le_add hn hx)

theorem size_ite_le {p : Prop} [Decidable p] (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) :
    ν.size (if p then x else y) ≤ G^[i] b := by
  split_ifs
  · exact hG.up hx le_rfl
  · exact hG.up hy le_rfl

theorem val_sum_le_log_card {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∑ l ∈ s, u l) ≤ G^[i + 1] b := by
  refine (ν.size_sum_le_card_mul_add_one hu).trans ?_
  refine le_trans ?_ (hG.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))
  nlinarith

theorem size_prod_le_iterate {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∏ l ∈ s, u l) ≤ G^[i + 1] b := by
  exact (ν.size_prod_le_card_mul hu).trans (hG.val_prod_le_add hs le_rfl)

theorem size_det_le_iterate [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.size M.det ≤ G^[i + 3] b := by
  rw [Nat.card_eq_fintype_card] at hα
  refine (ν.size_det_le hM).trans ?_
  have h1 : Fintype.card α * G^[i] b + 1 ≤ G^[i + 1] b := by
    refine le_trans ?_ (hG.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))
    nlinarith
  exact hG.up (hG.val_prod_le_add (hG.factorial_le_growth hα) h1) (by omega)

theorem size_adjugate_entry_le_iterate [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (k l : α) : ν.size (M.adjugate k l) ≤ G^[i + 3] b := by
  rw [Matrix.adjugate_apply]
  refine ν.size_det_le_iterate hG hα fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hM p q

theorem size_cramer_entry_le_iterate [Fintype α] [DecidableEq α] {M : Matrix α α R} {v : α → R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (hWitness : ∀ k, ν.size (v k) ≤ G^[i] b) (k : α) :
    ν.size (M.cramer v k) ≤ G^[i + 3] b := by
  rw [Matrix.cramer_apply]
  refine ν.size_det_le_iterate hG hα fun p q => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact hWitness p
  · exact hM p q

theorem size_mulVec_le [Fintype β] {M : Matrix α β R} {v : β → R} (hβ : Nat.card β ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (hWitness : ∀ l, ν.size (v l) ≤ G^[i] b) (k : α) :
    ν.size (M.mulVec v k) ≤ G^[i + 2] b := by
  rw [Nat.card_eq_fintype_card] at hβ
  simp only [Matrix.mulVec, dotProduct]
  refine ν.val_sum_le_log_card hG (hG.up (by simpa using hβ) (Nat.le_succ i)) fun l _ => ?_
  exact ν.val_prod_le_add hG (hM k l) (hWitness l)

end Level

end RingSize2

end ArithmeticCore.FrobeniusProjectiveFiltration
