/- Reading edition
Defines binary vector comparison layers and states that at most (u + 1)² layers suffice to
detect all unequal inputs sharing a monotone key.
-/

module
public import Q.Analytic.I.IndicatorExtractionAndEndpointAgreement

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
open Classical
noncomputable section

def compareLayer {α : Type} [LinearOrder α] {u : ℕ} (l : BinaryVector u × Fin u) (it : BinaryVector u → α) (p : BinaryVector u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def SlotIndex2 {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BinaryVector u × Fin u) → (BinaryVector u → α) → Prop
  | [], _ => True
  | l :: gateCoeffs, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      SlotIndex2 key gateCoeffs (compareLayer l it)
def KeyConsistencyNetwork : Prop := ∀ u, ∃ ly : List (BinaryVector u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BinaryVector u → α, SlotIndex2 key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end FiniteConstructions
