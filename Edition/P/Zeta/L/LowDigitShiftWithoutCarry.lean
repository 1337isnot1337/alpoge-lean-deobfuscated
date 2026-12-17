/- Reading edition
This file proves six statements about shifting low digits modulo 2 ^ n.
val_add_intCast_of_in_range says that if 0 ≤ (a.val : ℤ) + t and (a.val : ℤ) + t < 2 ^ n, then
((a + (t : ZMod (2 ^ n))).val : ℤ) = a.val + t. join_add_intCast says that under the same two
inequalities, adding t to the low part before applying join2 equals applying join2 first and then
adding t in ZMod (2 ^ j), with the high part unchanged. shiftLow_eq_shiftModVector says that if
n ≤ k i for every i and the two inequalities hold at every coordinate α for gridLiftInt 𝓔 N x α,
then shiftLow 𝓔 N p x equals (splitEquiv2 hk).symm (shiftModVector 1 (splitEquiv2 hk p) x).
card_dyadic_shift_out_of_range_le bounds the number of a : ZMod (2 ^ n) failing the two
inequalities by |t|. card_filter_eval_mul_modulus is a counting identity: for Q on ZMod M, the
number of pairs whose first component at i satisfies Q, multiplied by M, equals the number of
residues satisfying Q multiplied by the cardinality of the whole product type.
card_shift_disagreement_le bounds the number of pairs where shiftLow disagrees with the
splitEquiv2 and shiftModVector description above: assuming NeZero N, n ≤ k i for every i, and
|(gridLiftInt 𝓔 N x α : ℝ)| ≤ gridLiftBound for every x and α, the count is at most
Fintype.card (CoordIndex2 κ m) * max gridLiftBound 0 / 2 ^ n times
Fintype.card (LowDigits κ m n × Top κ m k n) times Fintype.card (weightedSimplex 𝓔 N). Warning:
weightedSimplex is a shared name; no simplex condition is stated or used in this file, and its
elements enter only through gridLiftInt and through their cardinality.
-/

module

public import P.Zeta.D.DyadicLowHighSplittingEquivalence

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.CoordinateSplitting3

open ZeroEstimates AuxiliaryTheory

namespace CarryEstimates

theorem val_add_intCast_of_in_range {n : ℕ} (a : ZMod (2 ^ n)) (t : ℤ) (h0 : 0 ≤ (a.val : ℤ) + t)
    (h1 : (a.val : ℤ) + t < 2 ^ n) : ((a + (t : ZMod (2 ^ n))).val : ℤ) = a.val + t := by
  have ha : a + (t : ZMod (2 ^ n)) = (((a.val : ℤ) + t : ℤ) : ZMod (2 ^ n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ha, ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

theorem join_add_intCast {n j : ℕ} (a : ZMod (2 ^ n)) (h : ZMod (2 ^ (j - n))) (t : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + t) (h1 : (a.val : ℤ) + t < 2 ^ n) :
    join2 n j (a + (t : ZMod (2 ^ n)), h) = join2 n j (a, h) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
  have hValAddIntCast := val_add_intCast_of_in_range a t h0 h1
  have e : ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ)) =
      (a.val : ℤ) + t + 2 ^ n * h.val := by
    rw [Nat.cast_add, Nat.cast_mul, hValAddIntCast]
    push_cast
    ring
  unfold join2
  calc (((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j))
      = ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ) : ZMod (2 ^ j)) :=
        (Int.cast_natCast _).symm
    _ = (((a.val : ℤ) + t + 2 ^ n * h.val : ℤ) : ZMod (2 ^ j)) := by rw [e]
    _ = ((a.val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j)) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
        push_cast
        ring

theorem shiftLow_eq_shiftModVector {κ m N n : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (p : LowDigits κ m n × Top κ m k n) (x : weightedSimplex 𝓔 N)
    (h : ∀ α, 0 ≤ ((p.1 α).val : ℤ) + gridLiftInt 𝓔 N x α ∧ ((p.1 α).val : ℤ) + gridLiftInt 𝓔 N x α < 2 ^ n) :
    shiftLow 𝓔 N p x = (splitEquiv2 hk).symm (shiftModVector 1 (splitEquiv2 hk p) x) := by
  rw [Equiv.eq_symm_apply]
  funext α
  show splitEquiv2 hk (shiftLow 𝓔 N p x) α = splitEquiv2 hk p α + ((1 * gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ k α.2))
  rw [splitEquiv_apply, splitEquiv_apply]
  exact join_add_intCast (p.1 α) (p.2 α) _ (h α).1 (h α).2

theorem card_dyadic_shift_out_of_range_le {n : ℕ} (t : ℤ) :
    ((Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card : ℤ) ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_sub_cancel, Int.toNat_of_nonneg ht, abs_of_nonneg ht]
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico (0 : ℤ) (-t)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico (0 : ℤ) (-t)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg (by omega), abs_of_neg ht]

theorem card_filter_eval_mul_modulus {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] {M : ℕ} [NeZero M]
    (i : ι) (Q : ZMod M → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : (ι → ZMod M) × T => Q (p.1 i)).card * M =
      (Finset.univ.filter Q).card * Fintype.card ((ι → ZMod M) × T) := by
  let e : (ι → ZMod M) × T ≃ ZMod M × (({ j // j ≠ i } → ZMod M) × T) :=
    (Equiv.prodCongr (Equiv.piSplitAt i _) (Equiv.refl T)).trans (Equiv.prodAssoc _ _ _)
  have h1 := Fintype.card_congr ((e.subtypeEquiv (p := fun p => Q (p.1 i)) (q := fun s => Q s.1)
    (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := Q)))
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype] at h1
  have h2 : Fintype.card ((ι → ZMod M) × T) = M * Fintype.card (({ j // j ≠ i } → ZMod M) × T) := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

end CarryEstimates

open Classical in
theorem card_shift_disagreement_le {κ m N n : ℕ} [NeZero N] {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {gridLiftBound : ℝ} (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ gridLiftBound) :
    ((Finset.univ.filter fun p : (LowDigits κ m n × Top κ m k n) × weightedSimplex 𝓔 N =>
        shiftLow 𝓔 N p.1 p.2 ≠ (splitEquiv2 hk).symm (shiftModVector 1 (splitEquiv2 hk p.1) p.2)).card : ℝ) ≤
      Fintype.card (CoordIndex2 κ m) * max gridLiftBound 0 / 2 ^ n *
        (Fintype.card (LowDigits κ m n × Top κ m k n) * Fintype.card (weightedSimplex 𝓔 N)) := by
  let S : weightedSimplex 𝓔 N × CoordIndex2 κ m → Finset ((LowDigits κ m n × Top κ m k n) × weightedSimplex 𝓔 N) := fun xa =>
    (Finset.univ.filter fun p : LowDigits κ m n × Top κ m k n =>
      ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 ∧
        ((p.1 xa.2).val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 < 2 ^ n)) ×ˢ {xa.1}
  have hsub : (Finset.univ.filter fun p : (LowDigits κ m n × Top κ m k n) × weightedSimplex 𝓔 N =>
      shiftLow 𝓔 N p.1 p.2 ≠ (splitEquiv2 hk).symm (shiftModVector 1 (splitEquiv2 hk p.1) p.2)) ⊆
      Finset.univ.biUnion S := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hex : ∃ α, ¬ (0 ≤ ((q.1.1 α).val : ℤ) + gridLiftInt 𝓔 N q.2 α ∧
        ((q.1.1 α).val : ℤ) + gridLiftInt 𝓔 N q.2 α < 2 ^ n) := by
      by_contra hno
      exact hq.2 (CarryEstimates.shiftLow_eq_shiftModVector hk q.1 q.2 fun α => by
        by_contra hα
        exact hno ⟨α, hα⟩)
    obtain ⟨α, hα⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨(q.2, α), Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, Finset.mem_singleton_self _⟩⟩
  have hCardBound : ∀ xa : weightedSimplex 𝓔 N × CoordIndex2 κ m, ((S xa).card : ℝ) ≤
      max gridLiftBound 0 / 2 ^ n * (Fintype.card (LowDigits κ m n × Top κ m k n) : ℝ) := by
    intro xa
    have hc : (S xa).card = (Finset.univ.filter fun p : LowDigits κ m n × Top κ m k n =>
        ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 ∧
          ((p.1 xa.2).val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 < 2 ^ n)).card := by
      simp only [S, Finset.card_product, Finset.card_singleton, mul_one]
    have hf := CarryEstimates.card_filter_eval_mul_modulus (T := Top κ m k n) (M := 2 ^ n) xa.2
      (fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 < 2 ^ n))
    beta_reduce at hf
    have hb := CarryEstimates.card_dyadic_shift_out_of_range_le (n := n) (gridLiftInt 𝓔 N xa.1 xa.2)
    have hA : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤ max gridLiftBound 0 := by
      have h1 : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 ∧
          (a.val : ℤ) + gridLiftInt 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤
          ((|gridLiftInt 𝓔 N xa.1 xa.2| : ℤ) : ℝ) := by exact_mod_cast hb
      rw [Int.cast_abs] at h1
      exact h1.trans ((hR xa.1 xa.2).trans (le_max_left _ _))
    have hf' := congrArg (Nat.cast : ℕ → ℝ) hf
    push_cast at hf'
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hf']
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  calc _ ≤ ((Finset.univ.biUnion S).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ xa, ((S xa).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ simplexPlane : weightedSimplex 𝓔 N × CoordIndex2 κ m, max gridLiftBound 0 / 2 ^ n * (Fintype.card (LowDigits κ m n × Top κ m k n) : ℝ) :=
        Finset.sum_le_sum fun xa _ => hCardBound xa
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod (weightedSimplex 𝓔 N) (CoordIndex2 κ m), nsmul_eq_mul]
        push_cast
        ring

end ZetaTheory.Filter.CoordinateSplitting3
