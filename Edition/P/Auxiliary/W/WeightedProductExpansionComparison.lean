/- Reading edition
Given a tagged product expansion and size bounds, constructs wirings whose frame
evaluations at i₀ + k approximate the original sums at i₀ for bounded input weights.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.B.BalancedTagLayoutConstruction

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

theorem eval_of_tagged_product_expansion {𝓛 : LayeredLayout} {P : ProductExpansionParams} {k nR auxCount2 G q₀ u x : ℕ} {sideBound : Bool → ℕ} {E : (𝓛.GateInput → F) → LaurentPoly}
    {f : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly} (h : HasTaggedProductExpansion P k P.σ nR auxCount2 G q₀ u sideBound E
      fun w : 𝓛.Place2 × BinaryVector 𝓛.T' → BinaryVectorFn (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : sideBound false ≤ card 𝓛.GateIndex) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : auxCount2 ≤ G * (𝓛.internalWireCount * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.BoxRow ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.internalWireCount + 𝓛.externalWireCount + (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (hxLePow : x ≤ 2 ^ 𝓛.T) :
    ∃ wirings : WiringFamily 𝓛 x, ∀ L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, (∀ y, VarsInRange 0 P.i₀ (L y)) → ∑ y, weightedCoeffNorm P.Frame2.D (L y) ≤ 2 ^ P.c →
      CloseModInt (2 * k / 2 ^ P.Frame2.s) (frameEval P.Frame2.H P.i₀ (∑ y, L y * f y))
        (frameEval P.Frame2.H (P.i₀ + k) (∑ y, L y * ∑ κ, indicator2 (wirings.good κ) * (wirings.wiring κ).val E (𝓛.wireValue y))) := by
  obtain ⟨R, AuxIndex3, _, _, shiftedStep, V, hCoeffMem, hR, hDegreeEstimate, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.internalWireCount + 𝓛.externalWireCount +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := WiringConstruction.layout_budget_bounds hA
  obtain ⟨hNLower, hN, hkLower, hk⟩ := WiringConstruction.power_bounds_of_budget hA1 (by omega) (h7.trans hxLePow)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨tagMap, c0, c1⟩ := WiringConstruction.exists_internal_tag_embedding (InternalTag := AuxIndex3) (InternalCodeBit := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨functionFamily, tg, hF, hc, hw⟩ := hS false 𝓛.GateIndex _ _ (WiringConstruction.externalTagEmbedding (WiringConstruction.layoutOutputEquiv 𝓛)) tagMap (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (WiringConstruction.externalTagEmbedding_none _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BinaryVector 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let isGood := fun κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ DecodeBudget.Good P.σ shiftedStep fun r => κ (e r)
  obtain ⟨wiringAt, p1, p2⟩ := WiringConstruction.exists_bounded_evaluation_layout (domainPred := isGood) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.reindex2 e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV hNLower
    (by rw [Fintype.card_fin]; omega) h4
  have hIndexCard : card (BinaryVector 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have hSizeBound := p2.mask_by_indicator (hasGraphSizeBound.embedded_good_indicator e (w := 2 * 𝓛.T + 1) P.σ hCoeffMem.1 (by rw [hIndexCard, pow_succ]; omega))
  refine ⟨⟨fun κ => isGood fun p => κ p.1 p.2, fun κ => wiringAt fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    hSizeBound.le ?_ fun _ => rfl⟩, fun L l1 hLBound => ?_⟩
  · refine (WiringConstruction.combined_cost_le_pow_1030 (by omega) (by omega) ?_ (hV.addressed_optional_row_card_le (by omega))).trans hx
    rw [hIndexCard, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert WiringConstruction.weighted_sum_reindex_embedding hCoeffMem hQ e L l1 hLBound using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = indicator2 (isGood κ) * (wiringAt κ).val E _
    by_cases g : isGood κ
    · rw [(p1 κ g).2]
    · rw [bool_indicator_of_false g, zero_mul, zero_mul]

end
end AuxiliaryTheory.SignedSumProduct
