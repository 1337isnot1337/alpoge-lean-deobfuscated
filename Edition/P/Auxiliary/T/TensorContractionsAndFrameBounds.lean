/- Reading edition
Converts tagged contractions into bounded sums of signed factors times tensor products and
derives frame bounds under size, support, and valuation hypotheses.
-/

module

public import P.Auxiliary.F.FrameReductionsAndIntermediateBoxes
import P.Auxiliary.E.EncodedTagConsistency
import P.Auxiliary.I.IntervalModelSumIdentity
import P.Auxiliary.S.SignedMonomialTensorsAndRoleCovers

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

def HasSignedProductExpansion (P : ProductExpansionParams) (k σ₁ nR : ℕ) (width3 sz : Bool → ℕ) {X GateInput : Type} [Fintype X] [Fintype GateInput] (E : (GateInput → F) → LaurentPoly)
    (f : (X → F) → LaurentPoly) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (component2 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → LaurentPoly), boundedProductExpansion P k f component2 V ∧
    card R ≤ nR ∧ ∀ hundred_le_lam, ∃ polyMap : ((R ⊕ X) ⊕ Fin (width3 hundred_le_lam) × GateInput → F) → LaurentPoly, hasPlainSizeBound (sz hundred_le_lam) polyMap ∧ (∀ x, IsSign (polyMap x)) ∧
      ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → ∀ x,
        V κ x = ∑ w, polyMap (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem signed_expansion_of_tagged_network {P : ProductExpansionParams} {k σ₁ nR hu4 G q₀ u l Λ : ℕ} {sideBound : Bool → ℕ} {X BoxInputIndex BoxOutputIndex BoxRow : Type} [Fintype X] [Fintype BoxInputIndex]
    [Fintype BoxOutputIndex] [Fintype BoxRow] (e : X ≃ BoxInputIndex × BinaryVector l) {E : (BoxOutputIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly} {f : (X → F) → LaurentPoly}
    (h : HasTaggedProductExpansion P k σ₁ nR hu4 G q₀ u sideBound E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (sideBound b * (u + card (BoxOutputIndex ⊕ BoxRow × BinaryVector l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    HasSignedProductExpansion P k σ₁ nR sideBound (fun b => 2 * sideBound b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (sideBound b * card (BoxOutputIndex ⊕ BoxRow × BinaryVector l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, boxTagIndex, _, _, component2, V, hCoeffMem, hR, hDegreeEstimate, H⟩ := h
  have hX : card X = card (BoxInputIndex × BinaryVector l) := Fintype.card_congr e
  let ε : (X → F) ≃ (BoxInputIndex → LatticeExpression l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, component2, fun κ x => V κ (ε x), ?_, hR, fun hundred_le_lam => ?_⟩
  · simpa [ε] using hCoeffMem.reindex5 ε
  have h1 := h1 hundred_le_lam
  rw [mul_add (sideBound hundred_le_lam)] at h1
  have hInputCardLe : card BoxInputIndex ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨inputEmbedding, h0⟩ := exists_option_embedding_none_zero (A := BoxInputIndex) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨tagEmbedding, hTagNoneZero⟩ := exists_option_embedding_none_zero (A := boxTagIndex) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨family, tg, hF, -, hFamilyBound⟩ := H hundred_le_lam (Fin (sideBound hundred_le_lam)) (Fin Λ) (Fin Λ) inputEmbedding tagEmbedding (sideBound hundred_le_lam * u) (q₀ + 3 * Λ) Λ h0 hTagNoneZero
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := TagConsistency.consistency_index_card_le (BoxInputIndex := BoxInputIndex) (GateIndex := Fin (sideBound hundred_le_lam)) (BoxOutputIndex := BoxOutputIndex) (BoxRow := BoxRow) (l := l)
  have hEmbeddingEstimate := TagConsistency.combinedTensor e h0 hTagNoneZero hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at hEmbeddingEstimate
  refine ⟨_, @of_size_le .empty2 _ _ _ _ hEmbeddingEstimate ?_, fun _ => IsSign.indicator2 _, fun κ hκ x => TagConsistency.eq_sum_valid_assignments (hFamilyBound κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem frame_bound_of_signed_expansion [Val] {P : ProductExpansionParams} {k σ₁ nR T ambient x : ℕ} {width3 sz : Bool → ℕ} {X GateInput Q : Type} [Fintype X] [Fintype GateInput]
    [Fintype Q] {E : (GateInput → F) → LaurentPoly} {f : (X → F) → LaurentPoly} (h : HasSignedProductExpansion P k σ₁ nR width3 sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (ambient * 2 ^ T))
    (h3 : (card Q + ambient + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    FrameReduction P.Frame2 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + width3 false * card GateInput + nR + (k + 1) * T) +
            ambient * (sz true + width3 true * card GateInput + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + width3 false * card GateInput + 3 * T) + ambient * (nR + card X + width3 true * card GateInput + 3 * T)⟩
      (prodGates (T := T) (J := Q) f) (both (globalFlaggedConsistency (J := Q ⊕ Fin ambient) (CodeBit := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodGates (J := Q × Fin (width3 false) ⊕ Fin ambient × Fin (width3 true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  exists_layered_model hV hR H h0 hT h1 h2 h3 h4 h5

def centeredExponentDecoder (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryEncode v : ℤ) - 2 ^ d)

theorem extend_by_keyed_lookup [V : Val] {Frame2 : Frame} {T i c h D₁ m d k W : ℕ} {J GateInput : Type} [Fintype J] [Fintype GateInput] {E : (GateInput → F) → LaurentPoly}
    (hE : ∀ x, norm2 D₁ (E x) ≤ 2 ^ m ∧ VarsInRange 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ Frame2.D)
    (hV : ∀ j ≤ i, V.Has2 j (centeredExponentDecoder d)) (h3 : card GateInput + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : Frame2.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Frame2.s ≤ h) :
    FrameReduction Frame2 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodGates (T := T) (J := J) E)
      (deductionProduct (Q := Fin W) (J := Fin (2 ^ (2 * k))) (CodeBit := Fin (k - 2)) (Kv := Fin 2)) :=
  MonomialEncoding.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end AuxiliaryTheory.SignedSumProduct
