/- Reading edition
Constructs a bounded coloring that agrees on matched indices and controls each color count
within active groups, then establishes two related representation bounds.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.P.PermutationHittingAndTaggedPairs
public import P.Auxiliary.S.SignedReductionsAndSortingChecks
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.S.SingleLayerPairConsistencyFactorization
import P.Auxiliary.S.ShiftedLiftReductionForPairProducts
import P.Auxiliary.B.BalancedActiveKeyColorVectors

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

theorem exists_balanced_pair_coloring (J CodeBit Kg : Type) [Fintype J] [Fintype CodeBit] [Fintype Kg] (σ η : ℕ) (hIndexJ : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J × Fin η → F,
      hasGraphSizeBound (10 ^ 12 * card J * (card CodeBit + card Kg + σ + 1) ^ 5) col ∧ ∀ c, hasOppositePairs (fun j k => c (j, .inl k)) →
        (∀ i j, sameActiveKey (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, combinedTensor, h⟩ := LocalFactors.exists_balanced_key_coloring (CodeBit := CodeBit) (Kg := Kg) hIndexJ η
  ⟨col, LocalFactors.graph_size_mono combinedTensor (LocalFactors.coloring_size_le_quintic hη), h⟩

theorem paired_representation_small_index (T η : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv]
    (hIndexJ : card J ≤ 2 ^ (2 * η)) :
    ExactReduction (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card CodeBit + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card CodeBit + η + 1)) (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (CodeBit := Fin η) (Kv := Kv)) :=
  PairingNetwork.pair_consistency_complexity exists_balanced_pair_coloring T η Q J CodeBit Kv hIndexJ

theorem paired_representation_large_dimension (T N : ℕ) (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hIndexJ : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card CodeBit + T) ^ 8 ≤ 2 ^ T) :
    ExactReduction (100 * N * (card Kv + (card CodeBit + T) ^ 12)) (N * (card CodeBit + T) ^ 10) (100 * N * (card Kv + card CodeBit + T))
      (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Fin 3) (J := Fin (16 * N)) (CodeBit := Fin T) (Kv := Kv)) :=
  PairingNetwork.pairProduct_reduction_main exists_balanced_pair_coloring T N J CodeBit Kv hT hIndexJ h1 h2

end
end AuxiliaryTheory.SignedSumProduct
