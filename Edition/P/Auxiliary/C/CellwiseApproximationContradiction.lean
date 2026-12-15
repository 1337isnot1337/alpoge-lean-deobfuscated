/- Reading edition
Combines a bounded universal representation, an approximation hypothesis, and estimates
for individual cells to derive a contradiction under explicit numerical constraints.
-/

module

public import P.Auxiliary.G.GoodAssignmentSumAsTripleForm
public import P.Auxiliary.W.WeightedProductExpansionComparison
public import P.Auxiliary.T.TripleFormFamilySizeBounds
public import P.Auxiliary.B.BinaryValuationAndIntegerExtraction
public import P.Auxiliary.F.FrameReductionsAndIntermediateBoxes
import P.Auxiliary.S.ShiftInvariantLineAssembly
import P.Auxiliary.L.LayeredLineFamilyEstimates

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
    (y k₀ k₁ r h h₀ x layoutSize c₁ c m degreeExponent2 g m₁ m₃ b w finalScale : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.f670928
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
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (layoutSize + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x
  scaled_C_zero_add_beta_le_C_zero_aux : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.RestIndex
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.RestIndex) +
    10 ^ 4 * 2 ^ 𝓛.l * ((layoutSize + 𝓛.l + 𝓛.H + 2) * card 𝓛.Cell2 + (𝓛.l + 2) * card 𝓛.AuxIndex) ≤ finalScale
  hWLowerBound : (10 ^ 5 * (finalScale + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + Frame2.D < 2 ^ w
  combinedTensor : 10 ^ 7 * (10 ^ 5 * (finalScale + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.Place2 + 𝓛.T) ≤ y
  layoutSizeBound : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.layoutScale
  c1 : h / Frame2.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.AuxIndex * 2 ^ (𝓛.l + 1) + card 𝓛.Cell2 * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  parameterBound : card 𝓛.BlockIndex * (card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) + degreeExponent2) * 2 ^ 𝓛.T + m₃ ≤ m₁
  heightCostBound : (𝓛.H + 3) * (g + m₁) ≤ c
  massBound2 : (m + p.cm) * 2 ^ 𝓛.T + h / Frame2.D + 1 ≤ m₃
  auxiliaryBound3 : (𝓛.H + 4) * (g + m₃) + Frame2.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.Cell2 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ Frame2.s
  auxiliary_structure_of_components : 4 * r * (2 * (Frame2.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.AuxIndex * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.Cell2 * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ Frame2.Δ

section
open LayeredLineFamily
variable {𝓛 : LayeredLayout} {V : Val} {Frame2 : Frame} {p : BoxBudget} {y k₀ k₁ r h h₀ x layoutSize c₁ c m degreeExponent2 g m₁ m₃ b w finalScale : ℕ}
  (n : CellContradictionBounds 𝓛 V Frame2 p y k₀ k₁ r h h₀ x layoutSize c₁ c m degreeExponent2 g m₁ m₃ b w finalScale)
include n

private lemma CellContradictionBounds.exists_universal_diagonal_correction (hψ : 𝓛.IsGoodHash) (hn : 𝓛.HasRoutingCircuit layoutSize)
    {BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) → LaurentPoly}
    (hB : ∀ j, hasSizeWithAdvice (p.s + card 𝓛.RestIndex) p.α (BoundedWittIndex j)) :
    ∃ U : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, @hasTranslationInvariantSize Val.empty2 _ _ y U ∧ ∀ pairConsistencyIndicator : WiringFamily 𝓛 x, ∃ δ : LineDelta 𝓛, ∀ xl rightPoint,
      frameEval Frame2.H 1 (zeroVarMonomial h * U (assembleLine δ xl rightPoint)) = indicator2 (xl = rightPoint) / 2 +
        frameEval Frame2.H r (zeroVarMonomial h * pairConsistencyIndicator.tripleForm (cmFieldPropertiesProof δ) (fun j z a b => BoundedWittIndex j (join2 z a b)) xl rightPoint) := by
  have hCellsBound := (triple_form_family_size hψ hn n.cells n.ten_pow_eight_le_T n.b_le_T2 n.x1 n.scaled_C_zero_add_beta_le_C_zero_aux BoundedWittIndex hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, hPsiSpec⟩ := exists_scaled_integer_representation (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.hWLowerBound
    (by have := n.b2; omega) (representable_by_binary_valuation n.ok n.b1 n.b2 hCellsBound)
  obtain ⟨U, hU, hδ⟩ := exists_uniform_diagonal_perturbation (h₀ := h₀) (y := y) hΨ n.layoutSizeBound (by
    have h1 := n.combinedTensor
    have h2 := n.ten_pow_eight_le_T
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun pairConsistencyIndicator => (hδ pairConsistencyIndicator).imp fun δ H xl rightPoint => ?_⟩
  have h0 := truncEval_monomial_intCast (H := Frame2.H) (by rw [n.H0, n.hh]; omega)
  have h1 := hPsiSpec pairConsistencyIndicator (assembleLine δ xl rightPoint)
  simp only [wireValue_assembleLine, half_assembleLine, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, zeroVarMonomial, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = rightPoint
  · simp [q]; field_simp
  · simp [q]

private lemma CellContradictionBounds.split {E : (𝓛.GateInput → F) → LaurentPoly} (hψ : 𝓛.IsGoodHash) {U : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly} {pairConsistencyIndicator : WiringFamily 𝓛 x}
    (H : ∀ L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, (∀ z, VarsInRange 0 1 (L z)) → ∑ z, norm2 Frame2.D (L z) ≤ 2 ^ c₁ →
      IsNearInteger (2 * k₀ / 2 ^ Frame2.s) (frameEval Frame2.H 1 (∑ z, L z * U z))
        (frameEval Frame2.H (1 + k₀) (∑ z, L z * ∑ κ, indicator2 (pairConsistencyIndicator.good κ) * (pairConsistencyIndicator.exists_routing κ).val E (𝓛.wireValue z))))
    (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) :
    IsNearInteger (2 * k₀ / 2 ^ Frame2.s) (frameEval Frame2.H 1 (zeroVarMonomial h * U (assembleLine δ xl rightPoint))) (frameEval Frame2.H (1 + k₀)
      (zeroVarMonomial h * pairConsistencyIndicator.tripleForm (cmFieldPropertiesProof δ) (fun _ z a b => 𝓛.leadingCoefficientSpace (prodGates E) z * indicator2 (a = b)) xl rightPoint)) := by
  have h1 := H (fun z => indicator2 (z = assembleLine δ xl rightPoint) * zeroVarMonomial h) (fun z => (IsSign.indicator2 _).f670928.mul (vars_in_range_zero_monomial h)) (by
    rw [Fintype.sum_eq_single (assembleLine δ xl rightPoint) fun z hz => by simp [hz]]
    simpa using norm_pow_two_mono (norm_zero_monomial_le Frame2.D_pos h) n.c1)
  simp only [mul_assoc, sum_indicator_eq_mul_right] at h1
  have hl := half_assembleLine δ xl rightPoint 0
  have hr := half_assembleLine δ xl rightPoint 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [sum_good_val_eq_triple_form pairConsistencyIndicator hψ n.cells, wireValue_assembleLine] at h1
  change IsNearInteger _ _ (frameEval _ _ (_ * pairConsistencyIndicator.tripleForm _ _ (𝓛.cellsFromWires 0 _) (𝓛.cellsFromWires 1 _))) at h1
  rwa [hl, hr] at h1
end

open LayeredLineFamily in
theorem false_of_approximation_and_cells {𝓛 : LayeredLayout} {V : Val} {Frame2 : Frame} {p : BoxBudget} {y k₀ k₁ r h h₀ x layoutSize c₁ c m degreeExponent2 g m₁ m₃ b w finalScale : ℕ}
    (n : CellContradictionBounds 𝓛 V Frame2 p y k₀ k₁ r h h₀ x layoutSize c₁ c m degreeExponent2 g m₁ m₃ b w finalScale) {E : (𝓛.GateInput → F) → LaurentPoly} (hψ : 𝓛.IsGoodHash)
    (hn : 𝓛.HasRoutingCircuit layoutSize) (hE : ∀ z, norm2 Frame2.D (E z) ≤ 2 ^ degreeExponent2 ∧ VarsInRange 0 (1 + k₀) (E z))
    (hFunctionReduction : ∀ f : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, @hasTranslationInvariantSize Val.empty2 _ _ y f →
      ∃ pairConsistencyIndicator : WiringFamily 𝓛 x, ∀ L : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, (∀ z, VarsInRange 0 1 (L z)) → ∑ z, norm2 Frame2.D (L z) ≤ 2 ^ c₁ →
        IsNearInteger (2 * k₀ / 2 ^ Frame2.s) (frameEval Frame2.H 1 (∑ z, L z * f z))
          (frameEval Frame2.H (1 + k₀) (∑ z, L z * ∑ κ, indicator2 (pairConsistencyIndicator.good κ) * (pairConsistencyIndicator.exists_routing κ).val E (𝓛.wireValue z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      IntermediateBoxBound Frame2 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid hMidCondition hmid hCellRange2 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose BoundedWittIndex hB hPairBounds hLevelEstimate using fun j : Fin (𝓛.H + 1) =>
    (hCellRange2 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.f670928) (by omega) (by have := hj j p.f670928; omega)).tensorPow_regroup 𝓛.RestIndex n.faces
  obtain ⟨U, hU, hδ⟩ := n.exists_universal_diagonal_correction hψ hn hB
  obtain ⟨pairConsistencyIndicator, hIndSpec⟩ := hFunctionReduction U hU
  obtain ⟨δ, hδ⟩ := hδ pairConsistencyIndicator
  have g1 := n.g1
  have parameterBound := n.parameterBound
  have massBound2 := n.massBound2
  have auxiliaryBound3 := n.auxiliaryBound3
  rw [add_mul] at g1 massBound2
  have hExponentLe : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left massBound2)
  have hΓ : card 𝓛.ControlAssignment ≤ 2 ^ g := card_controlAssignment.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.CellAssignment ≤ 2 ^ g := card_cellAssignment.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + Frame2.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at auxiliaryBound3; omega
  have hMidNorm : ∀ j z (a b : BinaryVector 𝓛.T → 𝓛.RestIndex → F), norm2 Frame2.D (mid j z * indicator2 (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    norm_mul_sign_le_pow_two (norm_pow_two_mono (hmid j z).1 (by omega)) (IsSign.indicator2 _)
  have hMidRange : ∀ j z (a b : BinaryVector 𝓛.T → 𝓛.RestIndex → F), VarsInRange 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * indicator2 (a = b)) :=
    fun j z a b => (hmid j z).2.mul (IsSign.indicator2 _).f670928
  have hFirstEstimate := controlledApprox_lineFamily pairConsistencyIndicator (cmFieldPropertiesProof δ) h (r := r) (fun j => kernel_approx_diagonal (hMidCondition j)) (by omega) (by omega)
    (fun j z a b => (varsInRange_leadingSpace (fun z => (hE z).2) z).mul (IsSign.indicator2 _).f670928) hMidRange
    (fun j z a b => norm_mul_sign_le_pow_two (norm_pow_two_mono (normFromZero_leadingSpace_le (fun z => (hE z).1) z) (by omega)) (IsSign.indicator2 _))
    (fun j z a b => norm_pow_two_mono (hMidNorm j z a b) (by omega)) (by omega) hΓ hS n.heightCostBound
  have pure := multiplicity_near_integer_step pairConsistencyIndicator (cmFieldPropertiesProof δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (hMidRange j z a b).mono le_rfl (by have := hj j k₁; omega)) hMidNorm (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have hSecondEstimate := controlledApprox_lineFamily pairConsistencyIndicator (cmFieldPropertiesProof δ) h (r := r) (fun j => hLevelEstimate j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (hMidRange j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (hPairBounds j _).2) hMidNorm
    (fun j z a b => norm_pow_two_mono (hPairBounds j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at hSecondEstimate
  obtain ⟨A, hA, ha, hc⟩ := combine_half_identity_approximations (r := r) (fun xl rightPoint => hδ xl rightPoint ▸ n.split hψ hIndSpec δ xl rightPoint) hFirstEstimate pure hSecondEstimate
    (by omega)
  refine no_low_rank_half_identity_approx (R := 4 * r * (2 * (Frame2.D * h) + 1) ^ r * card 𝓛.ControlAssignment) card_cellAssignment A (hA.trans ?_) ha hc n.acc
    (card_controlAssignment (𝓛 := 𝓛) ▸ n.auxiliary_structure_of_components)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.f670928 : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end AuxiliaryTheory.SignedSumProduct
