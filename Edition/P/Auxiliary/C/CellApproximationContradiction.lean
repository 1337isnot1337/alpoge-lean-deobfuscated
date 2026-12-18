/- Reading edition
Bundles the numeric constraints for a layered layout and frame, builds a diagonal
correction with bounded translation-invariant size, and combines near-integer
approximation with per-cell bounds to derive a contradiction.
-/

module

public import P.Auxiliary.G.GoodChoiceSumEqualsTripleForm
public import P.Auxiliary.F.ForwardStepNearIntegerApproximation
public import P.Auxiliary.W.WiringFamilyTripleFormSize
public import P.Auxiliary.B.BinaryValuationAndIntegerReduction
public import P.Auxiliary.F.FrameReductionComposition
import P.Auxiliary.L.LineAssemblyShiftInvariance
import P.Auxiliary.L.LayeredLineFamilyApproximationBounds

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

structure CellContradictionBounds (𝓛 : LayeredLayout) (V : Val) (Frame2 : Frame) (p : BoxBudget)
    (y k₀ k₁ r h h₀ x depth7 c₁ c m normExp g m₁ m₃ b w finalScale : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.span
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : Frame2.H 0 = h
  H1 : Frame2.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : Frame2.H (r - 1) = h
  Hw : ∀ j, Frame2.H j < 2 ^ w
  ok : V.withinBounds Frame2.D 0 r
  b1 : card V.Index7 * 2 ^ V.a ≤ 2 ^ b
  b2 : 2 * Frame2.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  ten_pow_eight_le_T : 10 ^ 8 ≤ 𝓛.T
  b_le_T2 : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (depth7 + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x
  scaled_C_zero_add_beta_le_C_zero_aux : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.RestIndex
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.RestIndex) +
    10 ^ 4 * 2 ^ 𝓛.l * ((depth7 + 𝓛.l + 𝓛.H + 2) * card 𝓛.Cell2 + (𝓛.l + 2) * card 𝓛.AuxIndex) ≤ finalScale
  hWidthLower2 : (10 ^ 5 * (finalScale + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + Frame2.D < 2 ^ w
  combinedTensor : 10 ^ 7 * (10 ^ 5 * (finalScale + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.Place2 + 𝓛.T) ≤ y
  hSizeLe10 : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.layoutScale
  c1 : h / Frame2.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.AuxIndex * 2 ^ (𝓛.l + 1) + card 𝓛.Cell2 * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  hRegular18 : card 𝓛.BlockIndex * (card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) + normExp) * 2 ^ 𝓛.T + m₃ ≤ m₁
  heightCostBound : (𝓛.H + 3) * (g + m₁) ≤ c
  hMThreeLower : (m + p.cm) * 2 ^ 𝓛.T + h / Frame2.D + 1 ≤ m₃
  hHLower : (𝓛.H + 4) * (g + m₃) + Frame2.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.Cell2 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ Frame2.s
  auxiliary_structure_of_components : 4 * r * (2 * (Frame2.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.AuxIndex * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.Cell2 * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ Frame2.Δ

section
open LayeredLineFamily
variable {𝓛 : LayeredLayout} {V : Val} {Frame2 : Frame} {p : BoxBudget}
  {y k₀ k₁ r h h₀ x depth7 c₁ c m normExp g m₁ m₃ b w finalScale : ℕ}
  (n : CellContradictionBounds 𝓛 V Frame2 p y k₀ k₁ r h h₀ x depth7 c₁ c m normExp g m₁ m₃ b w finalScale)
include n

private lemma CellContradictionBounds.exists_universal_diagonal_correction (hψ : 𝓛.IsGoodHash) (hn : 𝓛.HasRoutingCircuit depth7)
    {BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) → LaurentPoly}
    (hB : ∀ j, hasSizeWithAdvice (p.s + card 𝓛.RestIndex) p.α (BoundedWittIndex j)) :
    ∃ U : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, @hasTranslationInvariantSize Val.empty2 _ _ y U ∧ ∀ pairConsistencyIndicator : WiringFamily 𝓛 x, ∃ δ : LineDelta 𝓛, ∀ xl rightPoint,
      frameEval Frame2.H 1 (zeroVarMonomial h * U (assembleLine δ xl rightPoint)) = indicator2 (xl = rightPoint) / 2 +
        frameEval Frame2.H r (zeroVarMonomial h * pairConsistencyIndicator.tripleForm (cmFieldPropertiesProof δ) (fun j z a b => BoundedWittIndex j (join2 z a b)) xl rightPoint) := by
  obtain ⟨Ψ, hΨ, hPsiSpec⟩ := exists_scaled_integer_representation (H := Frame2.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.hWidthLower2 (by have := n.b2; omega)
    (representable_by_binary_valuation n.ok n.b1 n.b2 ((triple_form_family_size (c := depth7) hψ hn n.cells n.ten_pow_eight_le_T n.b_le_T2 n.x1 n.scaled_C_zero_add_beta_le_C_zero_aux BoundedWittIndex hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, hUSpec⟩ := exists_uniform_diagonal_perturbation (h₀ := h₀) (y := y) hΨ n.hSizeLe10
    (by
      have := n.combinedTensor; have := n.ten_pow_eight_le_T
      rw [show 10 ^ 5 * (finalScale + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (finalScale + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun pairConsistencyIndicator => ?_⟩
  obtain ⟨δ, hδ⟩ := hUSpec pairConsistencyIndicator
  refine ⟨δ, fun xl rightPoint => ?_⟩
  have hs : zeroVarMonomial h = monomialOf (Finsupp.single 0 (Frame2.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, truncEval_monomial_intCast (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [hPsiSpec, half_assembleLine, half_assembleLine, if_pos rfl, if_neg one_ne_zero, wireValue_assembleLine, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = rightPoint <;> simp [hx] <;> field_simp <;> ring

private lemma CellContradictionBounds.split {E : (𝓛.GateInput → F) → LaurentPoly} (hψ : 𝓛.IsGoodHash) {U : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly}
    {pairConsistencyIndicator : WiringFamily 𝓛 x}
    (H : ∀ L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, (∀ z, VarsInRange 0 1 (L z)) → ∑ z, norm2 Frame2.D (L z) ≤ 2 ^ c₁ →
      IsNearInteger (2 * k₀ / 2 ^ Frame2.s) (frameEval Frame2.H 1 (∑ z, L z * U z))
        (frameEval Frame2.H (1 + k₀) (∑ z, L z * ∑ κ, indicator2 (pairConsistencyIndicator.good κ) * (pairConsistencyIndicator.exists_routing κ).val E (𝓛.wireValue z))))
    (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) :
    IsNearInteger (2 * k₀ / 2 ^ Frame2.s) (frameEval Frame2.H 1 (zeroVarMonomial h * U (assembleLine δ xl rightPoint))) (frameEval Frame2.H (1 + k₀)
      (zeroVarMonomial h * pairConsistencyIndicator.tripleForm (cmFieldPropertiesProof δ) (fun _ z a b => 𝓛.leadingCoefficientSpace (prodGates E) z * indicator2 (a = b)) xl rightPoint)) := by
  have hL := H (fun z => indicator2 (z = assembleLine δ xl rightPoint) * zeroVarMonomial h)
    (fun z => (IsSign.indicator2 _).varsInRange.mul (vars_in_range_zero_monomial h))
    (by
      rw [Finset.sum_eq_single (assembleLine δ xl rightPoint) (fun z _ hz => by simp [bool_indicator_of_false hz]) (by simp)]
      simpa using norm_pow_two_mono (norm_zero_monomial_le Frame2.D_pos h) n.c1)
  simp only [mul_assoc, sum_indicator_eq_mul_right] at hL
  rw [sum_good_val_eq_triple_form pairConsistencyIndicator hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.wireValue (assembleLine δ xl rightPoint) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else rightPoint := half_assembleLine δ xl rightPoint s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open LayeredLineFamily in
theorem false_of_approximation_and_cells {𝓛 : LayeredLayout} {V : Val} {Frame2 : Frame} {p : BoxBudget}
    {y k₀ k₁ r h h₀ x depth7 c₁ c m normExp g m₁ m₃ b w finalScale : ℕ}
    (n : CellContradictionBounds 𝓛 V Frame2 p y k₀ k₁ r h h₀ x depth7 c₁ c m normExp g m₁ m₃ b w finalScale) {E : (𝓛.GateInput → F) → LaurentPoly}
    (hψ : 𝓛.IsGoodHash)
    (hn : 𝓛.HasRoutingCircuit depth7) (hE : ∀ z, norm2 Frame2.D (E z) ≤ 2 ^ normExp ∧ VarsInRange 0 (1 + k₀) (E z))
    (hUniversal2 : ∀ f : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, @hasTranslationInvariantSize Val.empty2 _ _ y f →
      ∃ pairConsistencyIndicator : WiringFamily 𝓛 x, ∀ L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, (∀ z, VarsInRange 0 1 (L z)) →
        ∑ z, norm2 Frame2.D (L z) ≤ 2 ^ c₁ →
        IsNearInteger (2 * k₀ / 2 ^ Frame2.s) (frameEval Frame2.H 1 (∑ z, L z * f z))
          (frameEval Frame2.H (1 + k₀) (∑ z, L z * ∑ κ, indicator2 (pairConsistencyIndicator.good κ) * (pairConsistencyIndicator.exists_routing κ).val E (𝓛.wireValue z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      IntermediateBoxBound Frame2 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold IntermediateBoxBound at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.hMThreeLower; have := n.hRegular18; have := n.hHLower; have := Nat.zero_le (h / Frame2.D); have := n.hr
  have hBAtShift := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.span)
    (Nat.le_add_right _ _) (by have := hj j p.span; omega)).tensorPow_regroup 𝓛.RestIndex n.faces
  choose BoundedWittIndex haBound3 hBoundPair hIterBound8 using hBAtShift
  obtain ⟨U, hU, hUSpec2⟩ := n.exists_universal_diagonal_correction hψ hn haBound3
  obtain ⟨pairConsistencyIndicator, hPBound⟩ := hUniversal2 U hU
  obtain ⟨δ, hδ⟩ := hUSpec2 pairConsistencyIndicator
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have hHeightMulExpand : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.ControlAssignment ≤ 2 ^ g :=
    card_controlAssignment ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.CellAssignment ≤ 2 ^ g :=
    card_cellAssignment ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : BinaryVector 𝓛.T → 𝓛.RestIndex → F),
      norm2 Frame2.D (mid j z * indicator2 (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    norm_mul_sign_le_pow_two (norm_pow_two_mono (hM j z).1 hk) (IsSign.indicator2 _)
  obtain ⟨A, hALe, hAStep, hCeilBound⟩ := combine_half_identity_approximations (r := r)
    (fun xl rightPoint => by have := n.split hψ hPBound δ xl rightPoint; rwa [hδ, n.hr] at this)
    (controlledApprox_lineFamily pairConsistencyIndicator (cmFieldPropertiesProof δ) h (r := r) (fun j => kernel_approx_diagonal (hR j)) (by omega) (by omega)
      (fun j z a b => (varsInRange_leadingSpace (fun z => (hE z).2) z).mul (IsSign.indicator2 _).varsInRange)
      (fun j z a b => (hM j z).2.mul (IsSign.indicator2 _).varsInRange)
      (fun j z a b => norm_mul_sign_le_pow_two (norm_pow_two_mono (normFromZero_leadingSpace_le (fun z => (hE z).1) z) (by omega))
        (IsSign.indicator2 _)) (nm _ (by omega)) (by omega) hg hS n.heightCostBound)
    (multiplicity_near_integer_step pairConsistencyIndicator (cmFieldPropertiesProof δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (IsSign.indicator2 _).varsInRange)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (controlledApprox_lineFamily pairConsistencyIndicator (cmFieldPropertiesProof δ) h (fun j => hIterBound8 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (IsSign.indicator2 _).varsInRange)
      (fun j z a b => (hBoundPair j _).2)
      (nm m₃ (by omega))
      (fun j z a b => norm_pow_two_mono (hBoundPair j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine no_low_rank_half_identity_approx card_cellAssignment A (hALe.trans ?_) hAStep hCeilBound n.acc n.auxiliary_structure_of_components
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [card_controlAssignment]; push_cast; ring
end
end AuxiliaryTheory.SignedSumProduct
