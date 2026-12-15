/- Reading edition
Gives graph size bounds for the map reading a table at a position shifted by input bits
and for the indicator that selected coordinates equal a fixed constant vector.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelectionPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2
variable {ι : Type} {l codeLength : ℕ}

lemma shifted_lookup_graph_size (sh : Fin l → ι) (u : BinaryVector l → ι) :
    hasGraphSizeBound (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold hasGraphSizeBound
  refine (circuit_lookup_eq (ι := ι ⊕ BinaryVector l) (J := BinaryVector l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (DependsOnOneCoord.coord3 _).map (j k + ·)) (fun _ _ => DependsOnOneCoord.coord3 _) (fun _ _ => DependsOnOneCoord.coord3 _)).mono
    (by simp) fun x => bool_indicator_congr ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma coordinate_equality_graph_size (baseSelection : Fin codeLength → ι) (c : Fin codeLength → F) :
    hasGraphSizeBound (5 * codeLength + 1) fun x (_ : Unit) => indicator2 ((fun i => x (baseSelection i)) = c) := by
  unfold hasGraphSizeBound
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (Carry2.binary_lt_with_carry codeLength (ι := ι ⊕ Unit) (a := fun x i => x (.inl (baseSelection i)) + c i)
    (b := fun _ _ => 0) (fun i => (DependsOnOneCoord.coord3 _).map (· + c i)) (fun _ => DependsOnOneCoord.const 0) (DependsOnOneCoord.const 1)
    (DependsOnOneCoord.coord3 (.inr ()))).mono
    le_rfl fun x => bool_indicator_congr ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, eq_indicator_iff_one_iff, binaryEncode_injective.eq_iff]
  simp [binaryEncode_eq_sum, funext_iff, h2]

end
end AuxiliaryTheory.SignedSumProduct
