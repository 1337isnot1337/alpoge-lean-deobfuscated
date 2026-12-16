/- Reading edition
For |J| <= 2^σ, iterates balanced bit labelings into bounded-graph η-bit colorings
constant on active keys with color counts < |class|/2^η + 1 under hasOppositePairs.
-/

module

public import P.Auxiliary.B.BalancedBitFromDoubledPairings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Coloring
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {J CodeBit Kg : Type} [Fintype J] [Fintype CodeBit] [Fintype Kg]

def appendPayload {L : Type} (c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ CodeBit) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma exists_balanced_key_coloring {σ : ℕ} (hIndexJ : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J × Fin η → F,
    hasGraphSizeBound (η * (10 ^ 8 * card J * (card CodeBit + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, hasOppositePairs (fun j k => c (j, .inl k)) →
      (∀ i j, sameActiveKey (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, hasSizeBound_of_pointwise_eq representable_one fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, hColSize, hcol⟩ := ih
    obtain ⟨bit, hBitSize, hBitSpec⟩ := exists_balanced_key_labeling (CodeBit := CodeBit) (Kg := Kg ⊕ Fin η) hIndexJ
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (appendPayload c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine hasSizeBound_of_pointwise_eq (of_size_le (indicator_and (reindex_vars hColSize (Sum.map id fun p => (p.1, p.2.succ))) (reindex_vars hBitSize (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => bool_indicator_congr ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ CodeBit) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          appendPayload (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨hBitConst, hBitBal⟩ := hBitSpec (appendPayload c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨hBitConst i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := hBitBal (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [appendPayload, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma coloring_size_le_quintic {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end AuxiliaryTheory.SignedSumProduct.Coloring
