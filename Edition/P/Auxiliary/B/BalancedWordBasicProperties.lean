/- Reading edition
Defines words in which every symbol occurs equally often and shows this is stable under
position and symbol permutations, composition with balanced maps, and coordinate
restriction, with existence and a weighted summation identity.
-/

module

public import Mathlib

@[expose] public section

open Finset
namespace AuxiliaryTheory.PlanarValuation.BalancedWords

variable {K A B : Type*} [Fintype K] [Fintype A] [DecidableEq A] {k : ℕ}

def IsBalanced (k : ℕ) (ω : K → A) : Prop := ∀ a, #{i | ω i = a} * Fintype.card A = k

theorem IsBalanced.permute_positions {ω : K → A} (h : IsBalanced k ω) (σ : Equiv.Perm K) :
    IsBalanced k fun i => ω (σ i) := by
  intro a
  rw [← h a, card_equiv (s := {i | ω (σ i) = a}) σ (t := {i | ω i = a}) (by simp)]

theorem IsBalanced.permute_symbols {ω : K → A} (h : IsBalanced k ω) (τ : Equiv.Perm A) :
    IsBalanced k fun i => τ (ω i) := by
  intro a
  simpa only [Equiv.apply_eq_iff_eq_symm_apply] using h (τ.symm a)

theorem IsBalanced.exists_perm_positions {ω ω' : K → A} (h : IsBalanced k ω) (h' : IsBalanced k ω') :
    ∃ σ : Equiv.Perm K, ∀ i, ω (σ i) = ω' i := by
  have hc a : #{i | ω' i = a} = #{i | ω i = a} :=
    Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((h' a).trans (h a).symm)
  exact ⟨Equiv.ofFiberEquiv (f := ω') (g := ω) fun a =>
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, hc]), Equiv.ofFiberEquiv_map _⟩

theorem exists_balanced_word {m : ℕ} (hk : Fintype.card K = m * Fintype.card A) :
    ∃ ω : K → A, IsBalanced (Fintype.card K) ω := by
  obtain ⟨e⟩ := Fintype.card_eq.1 (by simp [hk] : Fintype.card K = Fintype.card (Fin m × A))
  refine ⟨fun i => (e i).2, fun a => ?_⟩
  rw [card_equiv (s := {i | (e i).2 = a}) e (t := univ ×ˢ {a})
      (fun i => by simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]),
    card_product, card_univ, Fintype.card_fin, card_singleton, mul_one, hk]

theorem IsBalanced.sum_mul_card_eq {R : Type*} [CommSemiring R] {ω : K → A} (h : IsBalanced k ω) (f : A → R) :
    (∑ i, f (ω i)) * Fintype.card A = k * ∑ a, f a := by
  rw [← sum_fiberwise univ ω fun i => f (ω i), Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_card_nsmul (b := f a) fun i hi => ?_, nsmul_eq_mul, ← h a]
  · push_cast
    ring
  exact congrArg f (mem_filter.1 hi).2

theorem IsBalanced.map [Nonempty A] [Fintype B] [DecidableEq B] {ω : K → A} (h : IsBalanced k ω)
    {r : A → B}
    (hr : IsBalanced (Fintype.card A) r) : IsBalanced k fun i => r (ω i) := by
  intro b
  have e := h.sum_mul_card_eq fun a => if r a = b then (1 : ℕ) else 0
  simp only [sum_boole, Nat.cast_id] at e
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A))
  rw [mul_right_comm, e, mul_assoc, hr b]

theorem is_balanced_of_equal_fibers {r : K → A} (h : ∀ a a', #{i | r i = a} = #{i | r i = a'}) :
    IsBalanced (Fintype.card K) r := by
  intro a
  have hK := card_eq_sum_card_fiberwise (f := r) (s := univ) (t := univ) (by intro _ _; simp)
  rw [card_univ] at hK
  rw [hK, sum_congr rfl fun a' _ => (h a a').symm, sum_const, card_univ, smul_eq_mul, mul_comm]

theorem is_balanced_restriction {N : Type*} [DecidableEq N] {I J : Finset N} (h : I ⊆ J) (X : N → Type*)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] :
    IsBalanced (Fintype.card ((n : J) → X n)) fun (b : (n : J) → X n) (n : I) => b ⟨n, h n.2⟩ := by
  apply is_balanced_of_equal_fibers
  intro a a'
  let g (c : (n : I) → X n) (b : (n : J) → X n) (n : J) : X n :=
    if hn : (n : N) ∈ I then c ⟨n, hn⟩ else b n
  have hRestrict4 c b : (fun n : I => g c b ⟨n, h n.2⟩) = c := funext fun n => dif_pos n.2
  have hGluePatch c c' b (hb : (fun n : I => b ⟨n, h n.2⟩) = c) : g c (g c' b) = b := by
    subst hb
    funext n
    by_cases hn : (n : N) ∈ I
    · exact dif_pos hn
    · exact (dif_neg hn).trans (dif_neg hn)
  refine card_nbij' (g a') (g a) ?_ ?_ ?_ ?_ <;> intro b hb <;> simp only [mem_coe, mem_filter,
    mem_univ, true_and] at hb ⊢
  · exact hRestrict4 a' b
  · exact hRestrict4 a b
  · exact hGluePatch a a' b hb
  · exact hGluePatch a' a b hb

end AuxiliaryTheory.PlanarValuation.BalancedWords
