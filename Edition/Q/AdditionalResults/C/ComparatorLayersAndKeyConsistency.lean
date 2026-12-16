/- Reading edition
Defines compareLayer, layerwise key consistency, and the claim KeyConsistencyNetwork
that at most (u + 1)² layers test if equal monotone key values force equal outputs.
-/

module
public import Q.AdditionalResults.E.EndpointCoordinateAgreement

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
open Classical
noncomputable section

def compareLayer {α : Type} [LinearOrder α] {u : ℕ} (l : BinaryVector u × Fin u) (it : BinaryVector u → α) (p : BinaryVector u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def LayersKeyConsistent {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BinaryVector u × Fin u) → (BinaryVector u → α) → Prop
  | [], _ => True
  | l :: restLayers, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      LayersKeyConsistent key restLayers (compareLayer l it)
def KeyConsistencyNetwork : Prop := ∀ u, ∃ ly : List (BinaryVector u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BinaryVector u → α, LayersKeyConsistent key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end FiniteConstructions
