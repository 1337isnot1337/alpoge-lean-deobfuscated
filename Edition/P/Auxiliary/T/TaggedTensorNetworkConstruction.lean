/- Reading edition
Defines tensor contractions with uniquely placed external inputs and paired internal
variables, then combines encoding and counting bounds to construct a bounded family of
such contractions.
-/

module

public import P.Auxiliary.D.DyadicProductsOfShiftedBaseFunctions
public import P.Auxiliary.I.IterativeEncodingCore
import P.Auxiliary.G.GraphSizeOfDyadicPortRouting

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

open DecodeBudget

def IsTaggedContraction {BoxInputIndex BoxTagIndex GateIndex BoxOutputIndex BoxRow : Type} [Fintype BoxTagIndex] [Fintype GateIndex] {l : ℕ} (E : (BoxOutputIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly)
    (gateValues : GateIndex → BoxOutputIndex → F) (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (v : (BoxInputIndex → LatticeExpression l) → LaurentPoly) : Prop :=
  (∀ o, ∃! s : GateIndex × BoxRow, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : GateIndex × BoxRow, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : BoxTagIndex → LatticeExpression l, indicator2 (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (gateValues j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def encodeNetwork {BoxInputIndex BoxTagIndex GateIndex BoxOutputIndex BoxRow InputCodeIndex AuxiliaryBounds : Type} (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F) (gateValues : GateIndex → BoxOutputIndex → F)
    (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (y : GateIndex × (BoxOutputIndex ⊕ BoxRow × (InputCodeIndex ⊕ AuxiliaryBounds ⊕ Unit))) : F :=
  y.2.elim (gateValues y.1) fun z => z.2.elim (c1_2 ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (card_fin_fun_le_pow_self (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      indicator2 (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def HasTaggedProductExpansion (P : ProductExpansionParams) (k σ₁ nR hu4 G q₀ u : ℕ) (sideBound : Bool → ℕ) {BoxInputIndex BoxOutputIndex BoxRow : Type} [Fintype BoxInputIndex] [Fintype BoxRow] {l : ℕ}
    (E : (BoxOutputIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly) (f : (BoxInputIndex → LatticeExpression l) → LaurentPoly) : Prop :=
  ∃ (R BoxTagIndex : Type) (_ : Fintype R) (_ : Fintype BoxTagIndex) (component2 : R → Option (ℕ × Bool)) (V : (R → F) → (BoxInputIndex → LatticeExpression l) → LaurentPoly),
    boundedProductExpansion P k f component2 V ∧ card R ≤ nR ∧ card BoxTagIndex ≤ nR ∧
    ∀ (hundred_le_lam : Bool) (GateIndex InputCodeIndex AuxiliaryBounds : Type) [Fintype GateIndex] [Fintype InputCodeIndex] [Fintype AuxiliaryBounds] (c1_2 : Option BoxInputIndex ↪ (InputCodeIndex → F))
      (card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (AuxiliaryBounds → F)) (N q σ : ℕ), c1_2 none = 0 → card_fin_fun_le_pow_self none = 0 → sideBound hundred_le_lam ≤ card GateIndex → card GateIndex * u ≤ N →
      q₀ + card InputCodeIndex + card AuxiliaryBounds + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (gateValues : (R → F) → GateIndex → BoxOutputIndex → F) (tg : (R → F) → GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)),
        hasGraphSizeBound (N * q ^ 1020) (fun κ => encodeNetwork c1_2 card_fin_fun_le_pow_self (gateValues κ) (tg κ)) ∧
        (∀ κ, Good σ₁ component2 κ → G * #{s : GateIndex × BoxRow | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ hu4) ∧
        ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → IsTaggedContraction E (gateValues κ) (tg κ) (V κ)

private def encodeSlotTag {BoxInputIndex BoxTagIndex InputCodeIndex AuxiliaryBounds : Type} (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F)
    (o : Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) : InputCodeIndex ⊕ AuxiliaryBounds ⊕ Unit → F :=
  Sum.elim (c1_2 (o.bind Sum.getLeft?)) (Sum.elim (card_fin_fun_le_pow_self ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    indicator2 ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma encodeSlotTag_none {BoxInputIndex BoxTagIndex InputCodeIndex AuxiliaryBounds : Type} {c1_2 : Option BoxInputIndex → InputCodeIndex → F} {card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F}
    (hL : c1_2 none = 0) (hw : card_fin_fun_le_pow_self none = 0) : encodeSlotTag c1_2 card_fin_fun_le_pow_self none = 0 := by
  ext (k | k | k) <;> simp [encodeSlotTag, hL, hw]

private lemma encodeNetwork_eq_slot_codes {BoxInputIndex BoxTagIndex GateIndex BoxOutputIndex BoxRow InputCodeIndex AuxiliaryBounds : Type} (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F)
    (gateValues : GateIndex → BoxOutputIndex → F) (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) :
    encodeNetwork c1_2 card_fin_fun_le_pow_self gateValues tg = fun y => y.2.elim (gateValues y.1) fun z => encodeSlotTag c1_2 card_fin_fun_le_pow_self (tg y.1 z.1) z.2 := rfl

private lemma tagged_contraction_of_packing {l a hFirstCoord2 J M γ : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1))
    {cd : 𝓜.squareCoords → Fin hFirstCoord2 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C BoxInputIndex BoxTagIndex GateIndex : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype BoxTagIndex] [Fintype GateIndex]
    {st : X → Λ → Option (Option (BoxInputIndex ⊕ BoxTagIndex × Bool))} {op : X → C → (Λ → LatticeExpression l) → LaurentPoly} {v : (BoxInputIndex → LatticeExpression l) → LaurentPoly}
    (h : DyadicPortRouting.UniqueBlockPlacement γ st op GateIndex J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hab2 : ∀ v c, op v c = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c)) (hBounds2 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (hTagSpec : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (hWitness : ∀ x, v x = ∑ y : BoxTagIndex → LatticeExpression l, indicator2 (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, DyadicPortRouting.vertexSaturatedSum st op (Sum.elim x fun t => y t.1) v) :
    IsTaggedContraction (dyadicBlockProduct e cd J M γ) (DyadicPortRouting.initialLabelBit (GateIndex := GateIndex) e cd γ st op cl) (DyadicPortRouting.blockOutput γ st op) v := by
  refine ⟨fun o => DyadicPortRouting.unique_block_output_of_unique_state h (hBounds2 o), fun t => (hTagSpec t).imp
    (fun ht b => DyadicPortRouting.unique_block_output_of_unique_state h (ht b)) fun ht b => (DyadicPortRouting.no_block_output_iff h _).2 (ht b), fun x => ?_⟩
  simp only [hWitness, DyadicPortRouting.no_block_output_iff h, DyadicPortRouting.prod_dyadic_eq_prod_vertex_sums e cd h hl hc h0 hγ hab2]

private lemma weighted_active_count_bound {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C BoxInputIndex BoxTagIndex : Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype BoxInputIndex] {st : X → Λ → Option (Option (BoxInputIndex ⊕ BoxTagIndex))} {op : X → C → (Λ → LatticeExpression l) → LaurentPoly}
    (hX : 2 ^ I * card X ≤ a * n) (hBounds2 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + dist_sq_le_of_segment (DyadicPortRouting.activePort st op v true)) + dist_sq_le_of_segment (DyadicPortRouting.activePort st op v false)) ≤ a * (I + 2) * n + γ * card BoxInputIndex := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have hScaledBound := Nat.mul_le_mul_left γ (DyadicPortRouting.output_count_le_of_unique_left hBounds2)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, DyadicPortRouting.sum_active_input_count, DyadicPortRouting.sum_active_output_count]
  nlinarith

private lemma double_scaled_count_le {x a n Z γ c : ℕ} (hx : x ≤ a * n) (h : 16 * a * Z * n ≤ c) : 2 * (x * (5 * Z * γ)) ≤ c * γ :=
  calc 2 * (x * (5 * Z * γ)) ≤ 2 * (a * n * (8 * Z * γ)) := by gcongr; omega
    _ = 16 * a * Z * n * γ := by ring
    _ ≤ c * γ := Nat.mul_le_mul_right γ h

theorem exists_bounded_tagged_contractions {l a a' hFirstCoord2 I n₀ k σ₁ J M γ : ℕ} {𝓜 : BaseFamily l} {P : ProductExpansionParams} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a' + 1))
    {cd : 𝓜.squareCoords → Fin hFirstCoord2 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {BoxInputIndex : Type} [Fintype BoxInputIndex]
    {f : (BoxInputIndex → LatticeExpression l) → LaurentPoly} (h : hasBoundedEncoding 𝓜 P k σ₁ a I n₀ f) (hIndexJ : J = a * I + 1) (hγ : 1 ≤ γ) (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (sideBound : Bool → ℕ) (h2 : 2 * (a * (I + 2) * n₀ + γ * card BoxInputIndex) ≤ sideBound false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ sideBound true * 2 ^ M) :
    HasTaggedProductExpansion P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I) (10 ^ 5 + 4 * 2 ^ J * γ + hFirstCoord2 + (a' + 1) * (l + J)) (2 ^ M) sideBound
      (dyadicBlockProduct e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, BoxTagIndex, iR, _, _, _, hOpp2, st, op, component2, V, hCoeffMem, hR, hDegreeEstimate, hX, hΛ, hC, hst, hab2, hApprox, hGood, hBounds2,
    hTagSpec, hV⟩ := h
  refine ⟨R, BoxTagIndex, iR, hOpp2, component2, V, hCoeffMem, hR, hDegreeEstimate, ?_⟩
  intro hundred_le_lam GateIndex InputCodeIndex AuxiliaryBounds _ _ _ c1_2 card_fin_fun_le_pow_self N q σ hL hw hcap hN hq hσ hq₀
  have p0 : 0 < 2 ^ (a * I) := by positivity
  have hTwoPowJ : 2 ^ J = 2 ^ (a * I) * 2 := by rw [hIndexJ, pow_succ]
  have hPowLeMul := Nat.le_mul_of_pos_right (2 ^ J) hγ
  obtain ⟨cl, hl⟩ := exists_option_embedding_none_zero (A := Λ) (K := Fin J) (by simp; omega)
  have hGammaCardLe : γ * card X ≤ a * n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have hCardLe : card X ≤ a * n₀ := (Nat.le_mul_of_pos_left _ hγ).trans hGammaCardLe
  have hCapMul := Nat.mul_le_mul_right (2 ^ M * γ) hcap
  have hRouting : ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → DyadicPortRouting.UniqueBlockPlacement γ (st · · κ) (op · · κ) GateIndex J M := fun κ hκ => by
    refine DyadicPortRouting.unique_block_placement_of_capacity hγ h1 (by simp; omega) (le_trans ?_ hCapMul)
    cases hundred_le_lam
    · obtain ⟨g1, g2⟩ := hGood κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (weighted_active_count_bound (st := (st · · κ)) (op := (op · · κ)) hG hX (hBounds2 κ) g1
        (by convert g2))).trans h2
    · have c1 := DyadicPortRouting.total_weighted_port_count_le (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (sideBound true) _ γ ▸ double_scaled_count_le hCardLe h3)
  have hCardLeN : card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases hundred_le_lam
    · refine Nat.le_of_mul_le_mul_left (hGammaCardLe.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have : a * 2 * n₀ = 2 * (a * n₀) := by ring
      omega
    · refine hCardLe.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega : a ≤ 16 * a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => DyadicPortRouting.initialLabelBit e cd γ (st · · κ) (op · · κ) cl, fun κ => DyadicPortRouting.blockOutput γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a' + 1)] at hq hq₀
    simp only [encodeNetwork_eq_slot_codes]
    exact DyadicPortRouting.graph_size_dyadic_labels_and_outputs e cd hst hab2 hIndexJ hΛ hC cl (encodeSlotTag_none hL hw) hγ h1 hN hCardLeN (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hGood κ hκ).2
    convert DyadicPortRouting.card_block_outputs_le_state_count (hRouting κ (.inr hκ)) Sum.inr
  · exact tagged_contraction_of_packing e hc h0 hγ (hRouting κ hκ) hl (hApprox · · κ) (hBounds2 κ) (hTagSpec κ) (hV κ)

end
end AuxiliaryTheory.SignedSumProduct
