/- Reading edition
Packs lattice values, intermediate states, and routing data into one input and constructs
bounded checks for endpoint routing and auxiliary values.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
public import P.Auxiliary.L.LocalCircuitsWithAdvice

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

lemma hasFamilySizeWithAdvice.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly}
    {Ψ : I → (BinaryVector T → ι → F) → LaurentPoly} (h : hasFamilySizeWithAdvice s α Φ) (G : I → (BinaryVector T → ι → F) → BinaryVector T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = indicator2 (b = G i x) * Ψ i x) : hasFamilySizeWithAdvice (card κ + s) α Ψ :=
  h.sum2.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_indicator_eq_mul_right (G i x) fun _ => Ψ i x

namespace PackedStages
variable (𝓛 : LayeredLayout)

abbrev LatticeInputIndex := (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) × BinaryVector (𝓛.l + 1)
abbrev ParameterInputIndex := Fin 𝓛.k₀ ⊕ 𝓛.AuxIndex × BinaryVector (𝓛.l + 1)
abbrev StateSequenceIndex := Fin (𝓛.H + 1 + 1) × 𝓛.Cell2 × BinaryVector 𝓛.l
abbrev RoutingDataIndex := Fin (𝓛.H + 1) × 𝓛.GateVarIndex ⊕ 𝓛.Cell2 × Fin 𝓛.b ⊕ Fin 𝓛.firstRadius
abbrev PackedInputIndex := (LatticeInputIndex 𝓛 ⊕ ParameterInputIndex 𝓛 ⊕ StateSequenceIndex 𝓛) ⊕ RoutingDataIndex 𝓛

variable {𝓛}

def assembleBits (p : Wiring 𝓛) (g : BinaryVector 𝓛.T) : RoutingDataIndex 𝓛 → F :=
  Sum.elim (fun k => p.layerGateVars k.1 g k.2) (Sum.elim (fun k => p.change_support_weight_bound (g, k.1) k.2)
    fun r => indicator2 (p.layerOf (g, .inr (.inl (r, false))) ≠ none))
def endpointSlice (s : F) (w : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 → F) : 𝓛.CellAssignment := fun g k => w g (.inl k.1, Fin.cons s k.2)
def auxiliaryLatticeValues (w : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 → F) (a : BinaryVector 𝓛.T × Fin 𝓛.layoutScale) : LatticeExpression (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def stateAt (u : BinaryVector 𝓛.T → StateSequenceIndex 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.CellAssignment := fun g k => u g (e, k)
def packInputs (p : Wiring 𝓛) (w : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 → F) (γ : 𝓛.ControlAssignment) (u : BinaryVector 𝓛.T → StateSequenceIndex 𝓛 → F) (g : BinaryVector 𝓛.T) : PackedInputIndex 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (assembleBits p g)

lemma binary_encode_layer_bits_eq_and_lt (p : Wiring 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BinaryVector 𝓛.T × 𝓛.Cell2) :
    binaryEncode (p.change_support_weight_bound o) = (p.layerOf (o.1, .inl o.2)).elim 0 Fin.val ∧ binaryEncode (p.change_support_weight_bound o) < 𝓛.H + 1 := by
  have h : (p.layerOf (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.layerOf (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : binaryEncode (p.change_support_weight_bound o) = _ := binaryEncode_binaryDecode (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma card_layer_fiber_le {p : Wiring 𝓛} (hp : p.withinBounds) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | binaryEncode (p.change_support_weight_bound o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (binary_encode_layer_bits_eq_and_lt p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def endpointRoutingIndex (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) × BinaryVector 𝓛.l → PackedInputIndex 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma exists_endpoint_routing_check [V : Val] {c : ℕ} (hn : 𝓛.HasRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BinaryVector 𝓛.T → PackedInputIndex 𝓛 → F) → LaurentPoly, hasTranslationInvariantSize (c * card 𝓛.Cell2 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : Wiring 𝓛, p.withinBounds → ∀ w γ u, Θ (packInputs p w γ u) = p.routingConstraint s γ (endpointSlice s w) (stateAt u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (BinaryVector 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (endpointRoutingIndex s e i), ?_, fun p hp w γ u => ?_⟩
  · refine local_rules.mono (local_rules.comp (f := fun x i => x (endpointRoutingIndex s e i)) (hasTranslationInvariantSize.lift h1) fun _ => .coord3 _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : BinaryVector 𝓛.T × 𝓛.Cell2,
        (fun t => packInputs p w γ u o.1 (endpointRoutingIndex s e (.inl (o.2, t)))) = p.change_support_weight_bound o := fun _ => rfl
    refine (h2 (fun g i => packInputs p w γ u g (endpointRoutingIndex s e i)) (by simpa only [hk] using card_layer_fiber_le hp hb)
      fun o => by simpa only [hk] using (binary_encode_layer_bits_eq_and_lt p hb o).2).trans (bool_indicator_congr ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma exists_auxiliary_value_check [V : Val] : ∃ Θ : (BinaryVector 𝓛.T → PackedInputIndex 𝓛 → F) → LaurentPoly, hasTranslationInvariantSize (2 ^ (𝓛.l + 1) * (𝓛.firstRadius + 𝓛.layoutScale)) Θ ∧
    ∀ (p : Wiring 𝓛) w γ u, Θ (packInputs p w γ u) = p.outputConstraint γ (auxiliaryLatticeValues w) := by
  have hCoordProjections : ∀ k : 𝓛.AuxIndex × BinaryVector (𝓛.l + 1), DependsOnOneCoord fun x : PackedInputIndex 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .coord3 _
  have h := indicator_forall fun j : BinaryVector (𝓛.l + 1) => indicator_and
    (indicator_forall fun r : Fin 𝓛.firstRadius => atom_relation (DependsOnOneCoord.coord3 (.inr (.inr (.inr r)))) (hCoordProjections (.inr (.inl r), j))
      (hCoordProjections (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (indicator_forall fun a : Fin 𝓛.layoutScale => atom_relation (hCoordProjections (.inr (.inr a), j)) (DependsOnOneCoord.coord3 (.inl (.inl (.inr a, j))))
      (hCoordProjections (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, local_rules.mono (local_rules.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_boolIndicator]
  refine bool_indicator_congr (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [packInputs, assembleBits, indicator_eq_one_iff]

def stageInputIndex (c : Fin (𝓛.H + 1)) : 𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → PackedInputIndex 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma packed_stage_eq_join (p : Wiring 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => packInputs p w γ u g (stageInputIndex c i)) =
    join2 (p.layerInput c (γ, (𝓛.splitCellAssignment c (stateAt u c.castSucc)).1, (𝓛.splitCellAssignment c (stateAt u c.succ)).1))
      (𝓛.splitCellAssignment c (stateAt u c.castSucc)).2 (𝓛.splitCellAssignment c (stateAt u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end PackedStages

end
end AuxiliaryTheory.SignedSumProduct
