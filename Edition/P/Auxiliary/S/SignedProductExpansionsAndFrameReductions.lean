/- Reading edition
Converts bounded tagged contractions into signed product expansions and derives frame
reductions for gate products from expansion bounds or centered exponent decoding.
-/

module

public import P.Auxiliary.F.FrameReductionComposition
import P.Auxiliary.C.ConsistencyEncodingOfTaggedSources
import P.Auxiliary.I.IntervalModelVariableLayout
import P.Auxiliary.C.CombinedTensorGadgetConstruction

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

def HasSignedProductExpansion (P : ProductExpansionParams) (k σ₁ nR : ℕ) (inputSize sz : Bool → ℕ) {X GateInput : Type} [Fintype X] [Fintype GateInput]
    (E : (GateInput → F) → LaurentPoly) (f : (X → F) → LaurentPoly) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (component2 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → LaurentPoly),
    boundedProductExpansion P k f component2 V ∧
    card R ≤ nR ∧ ∀ hundred_le_lam, ∃ expression : ((R ⊕ X) ⊕ Fin (inputSize hundred_le_lam) × GateInput → F) → LaurentPoly,
      hasPlainSizeBound (sz hundred_le_lam) expression ∧ (∀ x, IsSign (expression x)) ∧
      ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → ∀ x,
        V κ x = ∑ w, expression (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem signed_expansion_of_tagged_network {P : ProductExpansionParams} {k σ₁ nR numRows G q₀ u l Λ : ℕ} {sideBound : Bool → ℕ} {X ExtraInput WireIndex BoxRow : Type}
    [Fintype X] [Fintype ExtraInput] [Fintype WireIndex] [Fintype BoxRow] (e : X ≃ ExtraInput × BinaryVector l)
    {E : (WireIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly} {f : (X → F) → LaurentPoly}
    (h : HasTaggedProductExpansion P k σ₁ nR numRows G q₀ u sideBound E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (sideBound b * (u + card (WireIndex ⊕ BoxRow × BinaryVector l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    HasSignedProductExpansion P k σ₁ nR sideBound (fun b => 2 * sideBound b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (sideBound b * card (WireIndex ⊕ BoxRow × BinaryVector l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, boxTagIndex, _, _, component2, V, hV, hR, hDegreeEstimate, hS⟩ := h
  let ε : (X → F) ≃ (ExtraInput → LatticeExpression l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (ExtraInput × BinaryVector l) := Fintype.card_congr e
  have hInputCardLeX : card ExtraInput ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, component2, fun κ x => V κ (ε x), ?_, hR, fun hundred_le_lam => ?_⟩
  · convert hV.reindex5 ε using 1
    funext x
    simp [ε]
  have hb := h1 hundred_le_lam
  obtain ⟨inputEmbedding, hL⟩ := exists_option_embedding_none_zero (A := ExtraInput) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨tagEmbedding, hw⟩ := exists_option_embedding_none_zero (A := boxTagIndex) (K := Fin Λ) (by simpa using hDegreeEstimate.trans_lt h2)
  obtain ⟨boxMap, tg, hF, -, hTagProperty⟩ := hS hundred_le_lam (Fin (sideBound hundred_le_lam)) (Fin Λ) (Fin Λ) inputEmbedding tagEmbedding
    (sideBound hundred_le_lam * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (sideBound hundred_le_lam * card (WireIndex ⊕ BoxRow × BinaryVector l))]) h3
  have hI : card (BoxCircuit.ConsistencyIndex (Fin (sideBound hundred_le_lam) × BoxRow) ExtraInput l) ≤ 2 ^ Λ := by
    refine (BoxCircuit.consistency_index_card_le (ExtraInput := ExtraInput) (GateIndex := Fin (sideBound hundred_le_lam)) (WireIndex := WireIndex) (BoxRow := BoxRow)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (sideBound hundred_le_lam * u)]
  have hA : sideBound hundred_le_lam * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * sideBound hundred_le_lam * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.empty2
  refine ⟨_, of_size_le (BoxCircuit.combinedTensor e hL hw hF hI) ?_, fun x => IsSign.indicator2 _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact BoxCircuit.eq_sum_valid_assignments (hTagProperty κ hκ) (ε x)

theorem frame_bound_of_signed_expansion [Val] {P : ProductExpansionParams} {k σ₁ nR T sizeFactor x : ℕ} {inputSize sz : Bool → ℕ} {X GateInput Q : Type}
    [Fintype X] [Fintype GateInput] [Fintype Q] {E : (GateInput → F) → LaurentPoly} {f : (X → F) → LaurentPoly}
    (h : HasSignedProductExpansion P k σ₁ nR inputSize sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (sizeFactor * 2 ^ T))
    (h3 : (card Q + sizeFactor + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    FrameReduction P.Frame2 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + inputSize false * card GateInput + nR + (k + 1) * T) +
            sizeFactor * (sz true + inputSize true * card GateInput + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
            x * T ^ 2,
            card Q * (nR + inputSize false * card GateInput + 3 * T) + sizeFactor * (nR + card X + inputSize true * card GateInput + 3 * T)⟩
      (prodGates (T := T) (J := Q) f)
      (both (globalFlaggedConsistency (J := Q ⊕ Fin sizeFactor) (CodeBit := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodGates (J := Q × Fin (inputSize false) ⊕ Fin sizeFactor × Fin (inputSize true)) E)) := by
  obtain ⟨R, _, component2, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left sizeFactor hR
  have hProdCard : card (BinaryVector T × Fin sizeFactor) = sizeFactor * 2 ^ T := by simp [mul_comm]
  have hW : sizeFactor ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right sizeFactor (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open ValuationTheory in
  refine ⟨AuxVar Q (Fin sizeFactor) R X (Fin T ⊕ Fin T) (Fin (inputSize false)) (Fin (inputSize true)) GateInput, inferInstance,
    intervalFactor (centeredMatrixOfCode finSumFinEquiv) component2 P.σ σ₁ R₀ R₁, outputMatrix e, ?_,
    (intervalModel_circuit_bound hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (isSign_intervalModel s₀ s₁ z).norm_from_zero_le, (isSign_intervalModel s₀ s₁ z).varsInRange⟩,
    dependsOnOneCoord_regroup e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left sizeFactor (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      inputSize false * card GateInput = u, inputSize true * card GateInput = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm sizeFactor, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BinaryVector T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : BinaryVector T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => IsSign.one2.varsInRange) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodGates, Fintype.prod_prod_type]
    · open ValuationTheory in
      rw [sum_intervalModel_eq hV.1 (hProdCard ▸ h2)
        (centered_matrix_of_code_inj_on _ (by rw [hProdCard, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def centeredExponentDecoder (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryEncode v : ℤ) - 2 ^ d)

theorem extend_by_keyed_lookup [V : Val] {Frame2 : Frame} {T i c h D₁ m d k W : ℕ} {J GateInput : Type} [Fintype J] [Fintype GateInput]
    {E : (GateInput → F) → LaurentPoly}
    (hE : ∀ x, norm2 D₁ (E x) ≤ 2 ^ m ∧ VarsInRange 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ Frame2.D)
    (hV : ∀ j ≤ i, V.Has2 j (centeredExponentDecoder d)) (h3 : card GateInput + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : Frame2.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Frame2.s ≤ h) :
    FrameReduction Frame2 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodGates (T := T) (J := J) E)
      (deductionProduct (Q := Fin W) (J := Fin (2 ^ (2 * k))) (CodeBit := Fin (k - 2)) (Kv := Fin 2)) := by
  exact MonomialEncoding.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end AuxiliaryTheory.SignedSumProduct
