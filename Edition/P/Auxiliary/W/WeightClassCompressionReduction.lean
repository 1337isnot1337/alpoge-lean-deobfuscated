/- Reading edition
Proves an exact reduction from flagged consistency products to a compressed form gated by
a growth predicate, with auxiliary sizes scaling like 8^j times width and alphabet sizes.
-/

module
public import P.Auxiliary.B.BoxSimulationBudgetsAndReductions
public import P.Auxiliary.R.RoutingSizeArithmeticAndConstruction
import P.Auxiliary.T.TagCoordinateBlockMerging
import P.Auxiliary.P.PairConsistencyForwardReductionStep

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

private lemma sixth_pow_mul_two_pow_le (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma prod_scheme_pair_indicator {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J CodeBit Kv : Type} (y : J × PairCode.ComplexSubfield CodeBit Kv → F) :
    (∏ κ : Fin (j + 1), if PairCode.InThresholdInterval a κ n then pairConsistencyIndicator y else 1) = pairConsistencyIndicator y := by
  obtain ⟨κ, hκ⟩ := PairCode.exists_weightClass h
  rcases (show pairConsistencyIndicator y = 1 ∨ pairConsistencyIndicator y = 0 by unfold pairConsistencyIndicator indicator2; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

theorem exists_sparse_pair_reduction : ∃ c, ∀ (T W a j k : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card CodeBit + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (Good : (BinaryVector T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Good S) ∧
      ExactReduction (c * 8 ^ j * W * a * (card CodeBit + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card CodeBit + card Kv + 1))
        (fun x : BinaryVector T → Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) → F =>
          indicator2 (Good fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * flaggedConsistencyProduct x)
        (flaggedConsistencyProduct (Q := Q') (J := J') (CodeBit := Fin j ⊕ CodeBit) (Kv := Kv)) := by
  obtain ⟨baseConst, hb⟩ := PairCode.pair_consistency_forward_step
  refine ⟨128 * (baseConst + 1) ^ 2, ?_⟩
  intro T W a j k Q J CodeBit Kv _ _ _ _ hQ hBound ha hW hWSpec hjT hTPowA
  rcases isEmpty_or_nonempty (Q × J) with hNonzero | hNonzero
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine ExactReduction.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert ExactReduction.comp (T := T) (g := flaggedConsistencyProduct (Q := Empty) (J := Empty) (CodeBit := Fin j ⊕ CodeBit) (Kv := Kv))
      (fun (_ : Q × J × PairCode.ComplexSubfield CodeBit Kv → F) (k : Empty × Empty × PairCode.ComplexSubfield (Fin j ⊕ CodeBit) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [flaggedConsistencyProduct, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, boolIndicator_true, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => PairCode.pairConsistency_eq_one_of_inactive fun i => ?_
    exact (hNonzero.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have hTwoPowJLeW : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨hNonzero.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hBound; omega
    · exact h
  have hIndexConstruction := sixth_pow_mul_two_pow_le j
  choose Q₁ J₁ hQIndep hJEq2 G Z hQ₁ hJ₁ hG hDataZ hFamily23 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J CodeBit Kv hQ hBound ha a0 (hj κ) hW hWSpec hTPowA
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ baseConst * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (baseConst * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = baseConst * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = baseConst * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    PairCode.exists_bucket_regrouping (Q := Q₁ κ) (J := J₁ κ) (CodeBit := CodeBit) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × PairCode.ComplexSubfield CodeBit Kv) := ⟨(hNonzero.some.1, hNonzero.some.2, PairCode.act2)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (baseConst * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (baseConst + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (baseConst + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (baseConst + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have hSubfieldCard : card (PairCode.ComplexSubfield CodeBit Kv) ≤ 2 * (card CodeBit + card Kv + 1) := by simp; omega
    have hCardProductBound : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ baseConst ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (baseConst * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = baseConst * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ baseConst * (j + 1) * a * (baseConst * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = baseConst ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans hIndexConstruction
    let r : (Q × J × PairCode.ComplexSubfield CodeBit Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × PairCode.ComplexSubfield CodeBit Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (baseConst * (j + 1) * 2 ^ j * a) × PairCode.ComplexSubfield (Fin j ⊕ CodeBit) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine PairCode.reduction_of_lifted_witness (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × PairCode.ComplexSubfield CodeBit Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, PairCode.act2))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × PairCode.ComplexSubfield CodeBit Kv)
          ≤ ∑ _κ : Fin (j + 1), baseConst ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card CodeBit + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (hCardProductBound κ) hSubfieldCard
        _ = 2 * baseConst ^ 2 * (j + 1) ^ 5 * W * a * (card CodeBit + card Kv + 1) := by simp; ring
        _ ≤ 2 * baseConst ^ 2 * (64 * 8 ^ j) * W * a * (card CodeBit + card Kv + 1) := by gcongr
        _ ≤ 128 * (baseConst + 1) ^ 2 * 8 ^ j * W * a * (card CodeBit + card Kv + 1) := by
            rw [show 2 * baseConst ^ 2 * (64 * 8 ^ j) = 128 * baseConst ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := hasFamilySizeWithAdvice.abelianProd fun κ : Fin (j + 1) => (hasFamilySizeWithAdvice.of_dist_le2 (I := Unit) (hFamily23 κ)).reindex2
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × PairCode.ComplexSubfield CodeBit Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (baseConst * (j + 1) ^ 5 * 2 ^ j * W * a * (card CodeBit + card Kv + k + 1))
            = baseConst * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card CodeBit + card Kv + k + 1) := by ring
          _ ≤ baseConst * (64 * 8 ^ j) * W * a * (card CodeBit + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (baseConst + 1) ^ 2 * 8 ^ j * W * a * (card CodeBit + card Kv + k + 1) := by
            rw [show baseConst * (64 * 8 ^ j) = 64 * baseConst * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [prod_boolIndicator]
        refine bool_indicator_congr ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc flaggedConsistencyProduct (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), pairConsistencyIndicator (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold flaggedConsistencyProduct
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, pairConsistencyIndicator (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, flaggedConsistencyProduct (Z κ x) := by unfold flaggedConsistencyProduct; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if PairCode.InThresholdInterval a κ (wt fun i => x g (q, i, PairCode.act2)) then pairConsistencyIndicator (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => hDataZ κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if PairCode.InThresholdInterval a κ (wt fun i => x g (q, i, PairCode.act2)) then pairConsistencyIndicator (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = flaggedConsistencyProduct x := by
            unfold flaggedConsistencyProduct
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => prod_scheme_pair_indicator ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le hBound)

end
end AuxiliaryTheory.SignedSumProduct
