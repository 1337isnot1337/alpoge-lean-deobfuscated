/- Reading edition
Combines a forward step hypothesis with cardinality and counting bounds to show that
weighted traces of bounded test functions against f are near-integer approximations of the
consistency-weighted sums.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.T.TaggedContractionRoutingBounds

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


theorem eval_of_tagged_product_expansion {𝓛 : LayeredLayout} {P : ProductExpansionParams} {k nR numRows G q₀ u x : ℕ} {sideBound : Bool → ℕ}
    {E : (𝓛.GateInput → F) → LaurentPoly}
    {f : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly} (h : HasTaggedProductExpansion P k P.σ nR numRows G q₀ u sideBound E
      fun w : 𝓛.Place2 × BinaryVector 𝓛.T' → LatticeExpression (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : sideBound false ≤ card 𝓛.GateIndex) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : numRows ≤ G * (𝓛.firstRadius * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.BoxRow ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.layoutScale +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (hLabelCardLeEightSq : x ≤ 2 ^ 𝓛.T) :
    ∃ pairConsistencyIndicator : WiringFamily 𝓛 x, ∀ L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, (∀ y, VarsInRange 0 P.i₀ (L y)) →
      ∑ y, norm2 P.Frame2.D (L y) ≤ 2 ^ P.c →
      IsNearInteger (2 * k / 2 ^ P.Frame2.s) (frameEval P.Frame2.H P.i₀ (∑ y, L y * f y))
        (frameEval P.Frame2.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, indicator2 (pairConsistencyIndicator.good κ) * (pairConsistencyIndicator.exists_routing κ).val E (𝓛.wireValue y))) := by
  obtain ⟨R, boxTagIndex, _, _, shiftedStep, V, hR, hRStep, hTPow, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.firstRadius + 𝓛.layoutScale +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.BlockIndex * (u + card 𝓛.WireIndex + card 𝓛.BoxRow) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, hBudgetAux⟩ := LayoutEncoding.volume2 hA.symm
  obtain ⟨a1, a2, a3, hPowerBounds⟩ := LayoutEncoding.power_bounds_of_budget hA1 (by omega) (h7.trans hLabelCardLeEightSq)
  have hIndexCard : card (BinaryVector 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨tagEmbedding, c0, c1⟩ := LayoutEncoding.exists_internal_tag_embedding (boxTagIndex := boxTagIndex) (AuxiliaryBounds := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨layout, tg, hF, hc, hw⟩ := hS false _ _ _ (LayoutEncoding.externalTagEmbedding (LayoutEncoding.layoutOutputEquiv 𝓛)) tagEmbedding _ q _
    (LayoutEncoding.externalTagEmbedding_none _) c0 h1 hBudgetAux (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BinaryVector 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [hIndexCard]; omega)
  obtain ⟨exists_routing, hValid, hLayoutBound⟩ := LayoutEncoding.exists_bounded_evaluation_layout
    (TaggedIndex := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ DecodeBudget.Good P.σ shiftedStep fun r => κ (e r))
    c0 c1 (hF.reindex2 fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (BinaryVector 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [hIndexCard]; omega : card (BinaryVector 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => exists_routing (Function.uncurry κ), fun κ hκ => (hValid _ hκ).1,
    (hLayoutBound.binomialRowFactor (hasGraphSizeBound.curve_point_gives_solution e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [hIndexCard, pow_succ]; omega))).le
      ((LayoutEncoding.combined_cost_le_pow_1030 (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.addressed_optional_row_card_le (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert LayoutEncoding.weighted_sum_reindex_embedding hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, indicator2]
  split_ifs with hκ
  · rw [(hValid κ hκ).2]
  · simp

end
end AuxiliaryTheory.SignedSumProduct
