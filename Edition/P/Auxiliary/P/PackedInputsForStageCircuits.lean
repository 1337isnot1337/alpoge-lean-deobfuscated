/- Reading edition
Packs lattice, parameter, state and routing data into one input index type and shows stage
and auxiliary evaluations are realized by translation-invariant circuits of explicitly
bounded size.
-/

module
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
public import P.Auxiliary.A.AssembledSourceCodesForLayout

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
  h.sum2.mono le_rfl le_rfl fun i x => by simp only [e]; exact sum_indicator_eq_mul_right (G i x) fun _ => Ψ i x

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

def endpointRoutingIndex (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) × BinaryVector 𝓛.l → PackedInputIndex 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma exists_endpoint_routing_check [V : Val] {c : ℕ} (hn : 𝓛.HasRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BinaryVector 𝓛.T → PackedInputIndex 𝓛 → F) → LaurentPoly, hasTranslationInvariantSize (c * card 𝓛.Cell2 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : Wiring 𝓛, p.withinBounds → ∀ w γ u, Θ (packInputs p w γ u) = p.routingConstraint s γ (endpointSlice s w) (stateAt u e) := by
  obtain ⟨Θ, hΘ, hThetaSpec⟩ := hn (BinaryVector 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (endpointRoutingIndex s e k), translated_mono_congr (hasTranslationInvariantSize.lift (by let _ : Val := Val.empty2; exact translated_comp_coordwise hΘ fun k => DependsOnOneCoord.coord3 (endpointRoutingIndex s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : BinaryVector 𝓛.T × 𝓛.Cell2) t => packInputs p w γ u o.1 (endpointRoutingIndex s e (.inl (o.2, t)))) = p.change_support_weight_bound := rfl
  have hk' (o : BinaryVector 𝓛.T × 𝓛.Cell2) : (fun t => packInputs p w γ u o.1 (endpointRoutingIndex s e (.inl (o.2, t)))) = p.change_support_weight_bound o := rfl
  show Θ (fun g k => packInputs p w γ u g (endpointRoutingIndex s e k)) = _
  rw [hThetaSpec _ (fun c' => by simp only [hk']; exact Wiring.stage_fiber_card_le hb ok c') (fun o => by rw [hk']; exact Wiring.encoded_stage_lt hb ok o)]
  rw [hk]
  refine bool_indicator_congr (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma exists_auxiliary_value_check [V : Val] : ∃ Θ : (BinaryVector 𝓛.T → PackedInputIndex 𝓛 → F) → LaurentPoly, hasTranslationInvariantSize (2 ^ (𝓛.l + 1) * (𝓛.firstRadius + 𝓛.layoutScale)) Θ ∧
    ∀ (p : Wiring 𝓛) w γ u, Θ (packInputs p w γ u) = p.outputConstraint γ (auxiliaryLatticeValues w) := by
  let P : BinaryVector (𝓛.l + 1) × (Fin 𝓛.firstRadius ⊕ Fin 𝓛.layoutScale) → (PackedInputIndex 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : hasSizeBound (2 ^ (𝓛.l + 1) * (𝓛.firstRadius + 𝓛.layoutScale)) fun y => indicator2 (∀ j, P j y) := by
    refine of_size_le (indicator_forall (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact atom_relation (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact atom_relation (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, indicator2 (∀ j, P j (x g)),
    translated_mono_congr (translated_product_of_local (reindex_vars hP fun i => ((0 : BinaryVector 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (indicator2 q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [bool_indicator_of_true, bool_indicator_of_false, hq]
  dsimp only
  rw [prod_boolIndicator]
  refine bool_indicator_congr (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, packInputs, assembleBits, auxiliaryLatticeValues, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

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
