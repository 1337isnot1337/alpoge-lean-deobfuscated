/- Reading edition
Bounds the size, norm and variable range of layered line family weights, and shows the
scaled triple form gives approximable families and near-integer sums under counting
hypotheses.
-/

module
public import P.Auxiliary.N.NormRankToolkitForLineFamilies
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : LayeredLayout}

lemma card_cellAssignment : card 𝓛.CellAssignment = 2 ^ (card 𝓛.Cell2 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [LayeredLayout.CellAssignment, pow_mul]

lemma card_controlAssignment : card 𝓛.ControlAssignment = 2 ^ ((𝓛.k₀ + card 𝓛.AuxIndex * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [LayeredLayout.ControlAssignment, pow_mul]

lemma normFromZero_leadingSpace_le {D normExp : ℕ} {E : (𝓛.GateInput → F) → LaurentPoly} (hE : ∀ z, norm2 D (E z) ≤ 2 ^ normExp) (x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) :
    norm2 D (𝓛.leadingCoefficientSpace (prodGates E) x) ≤ 2 ^ (card 𝓛.BlockIndex * (card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) + normExp) * 2 ^ 𝓛.T) := by
  have hB : card (BinaryVector 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.BlockIndex * (card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) + normExp) * 2 ^ 𝓛.T =
      card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (BinaryVector 𝓛.T) * (card 𝓛.BlockIndex * normExp) := by
    rw [hB]; ring
  rw [e]
  unfold LayeredLayout.leadingCoefficientSpace
  refine norm_sum_le_pow_two (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold prodGates
  refine norm_mul_sign_le_pow_two (norm_prod_le_pow_two fun g => norm_prod_le_pow_two fun j => hE _) ((IsSign.indicator2 _).mul ?_)
  unfold globalFlaggedConsistency pairConsistencyIndicator
  exact IsSign.indicator2 _

lemma varsInRange_leadingSpace {i : ℕ} {E : (𝓛.GateInput → F) → LaurentPoly} (hE : ∀ z, VarsInRange 0 i (E z)) (x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) :
    VarsInRange 0 i (𝓛.leadingCoefficientSpace (prodGates E) x) := by
  refine VarsInRange.sum2 fun sl _ => (IsSign.indicator2 _).varsInRange.mul ((IsSign.indicator2 _).varsInRange.mul ?_)
  exact VarsInRange.abelianProd fun g _ => VarsInRange.abelianProd fun j _ => hE _

abbrev LayerKernel (𝓛 : LayeredLayout) :=
  Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) → (BinaryVector 𝓛.T → 𝓛.RestIndex → F) → (BinaryVector 𝓛.T → 𝓛.RestIndex → F) → LaurentPoly

variable {x : ℕ} (P : WiringFamily 𝓛 x) (w : BinaryVector 𝓛.T × Fin 𝓛.layoutScale → LatticeExpression (𝓛.l + 1)) (h : ℕ)

def firstLineWeight (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : LaurentPoly := zeroVarMonomial h * (indicator2 (P.good fun g k => γ g (.inl k)) *
  ((P.exists_routing fun g k => γ g (.inl k)).outputConstraint γ w * (P.exists_routing fun g k => γ g (.inl k)).routingConstraint 0 γ x s))
def secondLineWeight (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : LaurentPoly := (P.exists_routing fun g k => γ g (.inl k)).routingConstraint 1 γ x s

lemma scaled_tripleForm_eq_lineFamily (squareSlot : LayerKernel 𝓛) (xl rightPoint : 𝓛.CellAssignment) : zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint =
    joinedRays 𝓛.splitCellAssignment (firstLineWeight P w h) (secondLineWeight P) (fun c z => squareSlot c ((P.exists_routing fun g k => z.1 g (.inl k)).layerInput c z)) xl rightPoint :=
  mul_line_family _ _ _ _

lemma isSign_secondLineWeight (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : IsSign (secondLineWeight P γ x s) := IsSign.indicator2 _

lemma varsInRange_firstLineWeight {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) : VarsInRange 0 i (firstLineWeight P w h γ x s) :=
  ((vars_in_range_zero_monomial h).mono le_rfl hi).mul ((IsSign.indicator2 _).mul ((IsSign.indicator2 _).mul (IsSign.indicator2 _))).varsInRange

lemma normFromZero_firstLineWeight_le {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.ControlAssignment) (x s : 𝓛.CellAssignment) :
    norm2 D (firstLineWeight P w h γ x s) ≤ 2 ^ m :=
  norm_pow_two_mono (norm_mul_sign_le_pow_two (norm_zero_monomial_le hD h) ((IsSign.indicator2 _).mul ((IsSign.indicator2 _).mul (IsSign.indicator2 _)))) hm

variable {Frame2 : Frame} {i k c m g r : ℕ} {squareSlot crossSlot : LayerKernel 𝓛}

lemma controlledApprox_lineFamily (H : ∀ j, kernelApprox Frame2 h (i + j.1 * k) k c (squareSlot j) (crossSlot j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b)) (e' : ∀ j z a b, VarsInRange 0 (i + j.1 * k + k) (crossSlot j z a b))
    (n : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, norm2 Frame2.D (crossSlot j z a b) ≤ 2 ^ m)
    (hm : h / Frame2.D + 1 ≤ m) (hΓ : card 𝓛.ControlAssignment ≤ 2 ^ g) (hS : card 𝓛.CellAssignment ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    IsCompatible2 Frame2.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (Frame2.ρ h r * card 𝓛.ControlAssignment * card 𝓛.CellAssignment / 2 ^ Frame2.Δ))
      (fun xl rightPoint => frameEval Frame2.H i (zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint))
      fun xl rightPoint => frameEval Frame2.H (i + (𝓛.H + 1) * k) (zeroVarMonomial h * P.tripleForm w crossSlot xl rightPoint) := by
  have L := controlled_approx_line_family (Frame2 := Frame2) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.ControlAssignment) (LeftIndex := 𝓛.CellAssignment)
    (Col := 𝓛.CellAssignment) 𝓛.splitCellAssignment (firstLineWeight P w h) (secondLineWeight P)
    (fun j (z : 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment) => squareSlot j ((P.exists_routing fun g' k' => z.1 g' (.inl k')).layerInput j z))
    (fun j (z : 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment) => crossSlot j ((P.exists_routing fun g' k' => z.1 g' (.inl k')).layerInput j z))
    (fun j => kernel_approx_reindex (Z' := 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment) (H j) fun z => (P.exists_routing fun g' k' => z.1 g' (.inl k')).layerInput j z)
    (varsInRange_firstLineWeight P w h hi) (fun γ x s => (isSign_secondLineWeight P γ x s).varsInRange) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (normFromZero_firstLineWeight_le P w h Frame2.D_pos hm) (fun γ x s => norm_sign_le_pow_two (isSign_secondLineWeight P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl rightPoint => by rw [scaled_tripleForm_eq_lineFamily]) fun xl rightPoint => by rw [scaled_tripleForm_eq_lineFamily]).mono ?_
  have hρ := rho_mono Frame2 h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma multiplicity_near_integer_step (hi : 1 ≤ i) (e : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b)) (n : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m)
    (hm : h / Frame2.D + 1 ≤ m) (hΓ : card 𝓛.ControlAssignment ≤ 2 ^ g) (hS : card 𝓛.CellAssignment ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + Frame2.s ≤ Frame2.H i) (xl rightPoint : 𝓛.CellAssignment) :
    IsNearInteger (1 / 2 ^ Frame2.s) (frameEval Frame2.H i (zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint))
      (frameEval Frame2.H (i + 1) (zeroVarMonomial h * P.tripleForm w squareSlot xl rightPoint)) := by
  rw [scaled_tripleForm_eq_lineFamily]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment) a b,
      VarsInRange 0 (i + 1) (squareSlot j ((P.exists_routing fun g' k' => z.1 g' (.inl k')).layerInput j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.ControlAssignment × 𝓛.ColumnAssignment × 𝓛.ColumnAssignment) a b,
      norm2 Frame2.D (squareSlot j ((P.exists_routing fun g' k' => z.1 g' (.inl k')).layerInput j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (vars_in_range_line_family 𝓛.splitCellAssignment (varsInRange_firstLineWeight P w h (by omega)) (fun γ x s => (isSign_secondLineWeight P γ x s).varsInRange) ce _ _)
    (norm_line_family_le 𝓛.splitCellAssignment (normFromZero_firstLineWeight_le P w h Frame2.D_pos hm) (fun γ x s => norm_sign_le_pow_two (isSign_secondLineWeight P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
