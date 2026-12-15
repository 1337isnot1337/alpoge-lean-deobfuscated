/- Reading edition
Defines a layered layout with hashed cell routing, its index types and assignments,
wirings with layer labels and validity, and the polynomial values and constraints
evaluated over such wirings.
-/

module

public import P.Auxiliary.T.TaggedTensorNetworkConstruction
public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.P.PartialMatchingAndBucketRouting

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

structure LayeredLayout where
  (T' l T H π b baseScale2 firstRadius layoutScale k₀ : ℕ)
  ε : BinaryVector T' × BinaryVector (l + 1) ≃+ BinaryVector T
  (BlockIndex WireIndex BoxRow : Type)
  [one_le_I_two : Fintype BlockIndex] [alpha_add_three_le_two_pow_I_two : Fintype WireIndex] [one_le_second_constant : Fintype BoxRow]
  ψ : (BinaryVector T × Fin (H + 1) × Fin π → Fin b → F) → BinaryVector T × Fin (H + 1) × Fin π →
    BinaryVector T × (Fin (H + 1) × Fin π ⊕ Fin baseScale2)
  cn : Fin (H + 1) × Fin π ⊕ Fin firstRadius × Bool ⊕ Fin layoutScale ↪ BinaryVector T
attribute [instance] LayeredLayout.one_le_I_two LayeredLayout.alpha_add_three_le_two_pow_I_two LayeredLayout.one_le_second_constant

namespace LayeredLayout
variable (𝓛 : LayeredLayout)
abbrev Cell2 := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev IsPlaneNorm := BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale)
abbrev GateIndex := BinaryVector 𝓛.T × Fin (𝓛.H + 1) × 𝓛.BlockIndex
abbrev CodeBit := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev AuxIndex := Fin 𝓛.baseScale2 ⊕ Fin 𝓛.firstRadius ⊕ Fin 𝓛.layoutScale
abbrev PortIndex := 𝓛.BlockIndex × 𝓛.BoxRow ⊕ Fin 𝓛.π ⊕ Fin 𝓛.baseScale2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale
abbrev GateVarIndex := 𝓛.BlockIndex × 𝓛.WireIndex ⊕ 𝓛.PortIndex × (Bool ⊕ 𝓛.CodeBit)
abbrev LayerInputIndex := 𝓛.GateVarIndex ⊕ 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × BinaryVector 𝓛.l
abbrev RestIndex := Fin 𝓛.H × Fin 𝓛.π × BinaryVector 𝓛.l
abbrev CellAssignment := BinaryVector 𝓛.T → 𝓛.Cell2 × BinaryVector 𝓛.l → F
abbrev ColumnAssignment := BinaryVector 𝓛.T → Fin 𝓛.π × BinaryVector 𝓛.l → F
abbrev ControlAssignment := BinaryVector 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F
abbrev Place2 := BinaryVector (𝓛.l + 1) × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale)
abbrev GateInput := 𝓛.WireIndex ⊕ 𝓛.BoxRow × BinaryVector (𝓛.l + 1)

def splitCellAssignment (c : Fin (𝓛.H + 1)) : 𝓛.CellAssignment ≃ 𝓛.ColumnAssignment × (BinaryVector 𝓛.T → 𝓛.RestIndex → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def centeredMatrixOfCode (n : 𝓛.IsPlaneNorm) : 𝓛.CodeBit → F := Sum.elim n.1 (𝓛.cn n.2)
def wireValue (x : BinaryVector 𝓛.T → 𝓛.Place2 → F) (o : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale)) : LatticeExpression (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def cellsFromWires (s : F) (x : BinaryVector 𝓛.T → 𝓛.Place2 → F) : 𝓛.CellAssignment := fun g p => 𝓛.wireValue x (g, .inl p.1) (Fin.cons s p.2)
def IsGoodHash : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | binaryEncode (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, binaryEncode (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → binaryEncode (k o) = p.1
def HasRoutingCircuit (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (BinaryVector 𝓛.T → 𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) × Kv → F) → LaurentPoly,
    @hasTranslationInvariantSize Val.empty2 _ _ (c * card 𝓛.Cell2 * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | binaryEncode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BinaryVector 𝓛.T × 𝓛.Cell2, binaryEncode (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = indicator2 (∀ g p v, x g (.inr (.inr p, v)) = maskedPushforward (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def portValue (x : 𝓛.LayerInputIndex → F) (sl : (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) (i : 𝓛.PortIndex) (j : BinaryVector (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def leadingCoefficientSpace (Φ : (BinaryVector 𝓛.T → 𝓛.BlockIndex × 𝓛.GateInput → F) → LaurentPoly) (x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) : LaurentPoly :=
  ∑ sl : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F,
    indicator2 (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (globalFlaggedConsistency (fun g (p : 𝓛.PortIndex × ((Bool ⊕ 𝓛.CodeBit) ⊕ BinaryVector (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.portValue (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end LayeredLayout

def prodGates {T : ℕ} {J GateInput : Type} [Fintype J] (E : (GateInput → F) → LaurentPoly) (x : BinaryVector T → J × GateInput → F) : LaurentPoly :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure Wiring (𝓛 : LayeredLayout) where
  gateCoeffs : 𝓛.GateIndex → 𝓛.WireIndex → F
  src : 𝓛.GateIndex → 𝓛.BoxRow → Option 𝓛.IsPlaneNorm

namespace Wiring
variable {𝓛 : LayeredLayout} (p : Wiring 𝓛)
def layerOf (n : 𝓛.IsPlaneNorm) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.GateIndex × 𝓛.BoxRow, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def change_support_weight_bound (o : BinaryVector 𝓛.T × 𝓛.Cell2) : Fin 𝓛.b → F := binaryDecode 𝓛.b ((p.layerOf (o.1, .inl o.2)).elim 0 Fin.val)
def withinBounds : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.layerOf (g, .inl q) ≠ none) ∧ (∀ g a, p.layerOf (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.layerOf (g, .inr (.inl (r, false))) = none ↔ p.layerOf (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | p.layerOf (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.GateInput → F) → LaurentPoly) (w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1)) : LaurentPoly :=
  ∑ y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1),
    indicator2 (∀ t, p.layerOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.gateCoeffs j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def nodeTag (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) : 𝓛.PortIndex → Option 𝓛.IsPlaneNorm :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, .inr r) ∧ p.layerOf (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.layerOf (g, .inr u) = some c then some (g, .inr u) else none))
def layerGateVars (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) : 𝓛.GateVarIndex → F :=
  Sum.elim (fun k => p.gateCoeffs (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => indicator2 (p.nodeTag c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.nodeTag c g k.1).elim 0 𝓛.centeredMatrixOfCode)
def routingConstraint (s : F) (γ : 𝓛.ControlAssignment) (x sg : 𝓛.CellAssignment) : LaurentPoly :=
  indicator2 (∀ g j, (∀ q, sg g (q, j) = maskedPushforward (fun _ => 1) (𝓛.ψ p.change_support_weight_bound) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = maskedPushforward (fun _ => 1) (𝓛.ψ p.change_support_weight_bound) (fun o => x o.1 (o.2, j)) (g, .inr r))
def outputConstraint (γ : 𝓛.ControlAssignment) (w : BinaryVector 𝓛.T × Fin 𝓛.layoutScale → LatticeExpression (𝓛.l + 1)) : LaurentPoly :=
  indicator2 (∀ g j, (∀ r, p.layerOf (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def layerInput (c : Fin (𝓛.H + 1)) (z : 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment) (g : BinaryVector 𝓛.T) : 𝓛.LayerInputIndex → F :=
  Sum.elim (p.layerGateVars c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def wiringCode (g : BinaryVector 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.WireIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
    (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.gateCoeffs (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.centeredMatrixOfCode n))
    fun k => (p.layerOf (g, k.1)).elim 0 fun c => k.2.elim 1 (binaryDecode 𝓛.b c)
end Wiring

structure WiringFamily (𝓛 : LayeredLayout) (x : ℕ) where
  good : (BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  exists_routing : (BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) → Wiring 𝓛
  ok : ∀ κ, good κ → (exists_routing κ).withinBounds
  fn : hasGraphSizeBound (x * 2 ^ 𝓛.T) fun (κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F) (y : BinaryVector 𝓛.T × Option _) =>
    indicator2 (good fun g k => κ (g, k)) * y.2.elim 1 ((exists_routing fun g k => κ (g, k)).wiringCode y.1)

def WiringFamily.tripleForm {𝓛 : LayeredLayout} {x : ℕ} (P : WiringFamily 𝓛 x) (w : BinaryVector 𝓛.T × Fin 𝓛.layoutScale → LatticeExpression (𝓛.l + 1))
    (squareSlot : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) → (BinaryVector 𝓛.T → 𝓛.RestIndex → F) → (BinaryVector 𝓛.T → 𝓛.RestIndex → F) → LaurentPoly)
    (xl rightPoint : 𝓛.CellAssignment) : LaurentPoly :=
  joinedRays 𝓛.splitCellAssignment (fun (γ : 𝓛.ControlAssignment) x s => indicator2 (P.good fun g k => γ g (.inl k)) *
      ((P.exists_routing fun g k => γ g (.inl k)).outputConstraint γ w * (P.exists_routing fun g k => γ g (.inl k)).routingConstraint 0 γ x s))
    (fun γ x s => (P.exists_routing fun g k => γ g (.inl k)).routingConstraint 1 γ x s)
    (fun c z => squareSlot c ((P.exists_routing fun g k => z.1 g (.inl k)).layerInput c z)) xl rightPoint

end
end AuxiliaryTheory.SignedSumProduct
