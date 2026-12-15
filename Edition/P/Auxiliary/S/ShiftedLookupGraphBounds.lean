/- Reading edition
Bounds the graph sizes of a lookup shifted by selected input bits and a test comparing
selected coordinates with a fixed vector.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelection

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2
variable {ι : Type} {l hFirstCoord2 : ℕ}

lemma shifted_lookup_graph_size (sh : Fin l → ι) (u : BinaryVector l → ι) :
    hasGraphSizeBound (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have extend_by_keyed_lookup := circuit_lookup_eq (ι := ι ⊕ BinaryVector l) (σ := l + 1) (J := BinaryVector l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (DependsOnOneCoord.coord3 (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => DependsOnOneCoord.coord3 (.inr p)) fun p _ => DependsOnOneCoord.coord3 (.inl (u p))
  refine extend_by_keyed_lookup.mono (by simp) fun x => boolIndicator_congr ?_
  simp only [funext_iff, forall_const]
  rfl

lemma coordinate_equality_graph_size (vals : Fin hFirstCoord2 → ι) (c : Fin hFirstCoord2 → F) :
    hasGraphSizeBound (5 * hFirstCoord2 + 1) fun x (_ : Unit) => indicator2 ((fun i => x (vals i)) = c) := by
  have cmp := SignedSumProduct.Carry2.binary_lt_with_carry hFirstCoord2 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (vals i)) - c i) (b := fun _ => 0)
    (fun i => (DependsOnOneCoord.coord3 (Sum.inl (vals i))).map (· - c i)) (fun _ => DependsOnOneCoord.const _) (DependsOnOneCoord.const 1) (DependsOnOneCoord.coord3 (.inr ()))
  refine congr_fun2 cmp fun x => boolIndicator_congr ?_
  have zero : binaryEncode (0 : Fin hFirstCoord2 → F) = 0 := by simp [binaryEncode_eq_sum]
  have gate : binaryEncode (fun i => x (.inl (vals i)) - c i) = binaryEncode (0 : Fin hFirstCoord2 → F) ↔ (fun i => x (.inl (vals i))) = c := by
    simp only [binaryEncode_injective.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, eq_indicator_iff_one_iff, Unique.forall_iff]

end
end AuxiliaryTheory.SignedSumProduct
