/- Reading edition
Establishes an auxiliary coloring property and gives explicit exact reduction bounds for
two families indexed by finite tag and value coordinates.
-/

module
public import P.Auxiliary.B.BoxSimulationBudgetsAndReductions
public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings
public import P.Auxiliary.S.SignMatrixAndSortingCircuits
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.S.SingleLayerPortRouting
import P.Auxiliary.P.PairProductReductionViaLocalLifts
import P.Auxiliary.M.MultiBitBalancedKeyColoring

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

private theorem pairing_network_of_local_factors : MainStep2.BucketColoringClaim := by
  intro J CodeBit Kg _ _ _ σ η hIndexJ hη
  obtain ⟨col, hf, h⟩ := LocalFactors.exists_balanced_key_coloring (J := J) (CodeBit := CodeBit) (Kg := Kg) hIndexJ η
  exact ⟨col, LocalFactors.graph_size_mono hf (LocalFactors.coloring_size_le_quintic hη), h⟩

theorem paired_representation_small_index (T η : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv]
    (hIndexJ : card J ≤ 2 ^ (2 * η)) :
    ExactReduction (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card CodeBit + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card CodeBit + η + 1)) (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (CodeBit := Fin η) (Kv := Kv)) :=
  MainStep2.pair_consistency_complexity pairing_network_of_local_factors T η Q J CodeBit Kv hIndexJ

theorem paired_representation_large_dimension (T N : ℕ) (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hIndexJ : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card CodeBit + T) ^ 8 ≤ 2 ^ T) :
    ExactReduction (100 * N * (card Kv + (card CodeBit + T) ^ 12)) (N * (card CodeBit + T) ^ 10) (100 * N * (card Kv + card CodeBit + T))
      (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Fin 3) (J := Fin (16 * N)) (CodeBit := Fin T) (Kv := Kv)) :=
  MainStep2.pairProduct_reduction_main pairing_network_of_local_factors T N J CodeBit Kv hT hIndexJ h1 h2

end
end AuxiliaryTheory.SignedSumProduct
