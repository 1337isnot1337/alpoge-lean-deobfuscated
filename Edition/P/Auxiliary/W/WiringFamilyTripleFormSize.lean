/- Reading edition
Bounds the size and advice parameters of the map sending a wiring family and assignment to
its triple form, assuming good hashing, a routing circuit, and per-cell gadget bounds.
-/

module
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.L.LayeredLayoutOutputVerification
import P.Auxiliary.T.TripleFormRepresentationBoundsPart2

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

theorem triple_form_family_size [V : Val] {𝓛 : LayeredLayout} {x c s α : ℕ} (hψ : 𝓛.IsGoodHash) (hn : 𝓛.HasRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x) (hLabelCardLeEightSq : x ≤ 2 ^ 𝓛.T)
    (BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) → LaurentPoly) (hB : ∀ c, hasSizeWithAdvice s α (BoundedWittIndex c)) :
    hasFamilySizeWithAdvice (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.Cell2 + (𝓛.l + 2) * card 𝓛.AuxIndex))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.Place2 → F) =>
      P.tripleForm (fun a => 𝓛.wireValue y (a.1, .inr a.2)) (fun c z a b => BoundedWittIndex c (join2 z a b)) (𝓛.cellsFromWires 0 y) (𝓛.cellsFromWires 1 y) := by
  have hc : PackedStages.RoutingDataFamilyBound 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    hasFamilySizeWithAdvice.mono (V := Val.empty2) (parameterized_layout_output_test hψ hn hb h5 h6 h7 hLabelCardLeEightSq) le_rfl le_rfl fun _ _ => by
      simp only [PackedStages.routing_data_eq_iff]
  exact (PackedStages.triple_form_family_bound hc hn hb hB).mono (PackedStages.quadratic_base_le_power h5 h6 h7)
    (PackedStages.parameter_overhead_le (A := 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1)) h5 h7) fun _ _ => rfl

end
end AuxiliaryTheory.SignedSumProduct
