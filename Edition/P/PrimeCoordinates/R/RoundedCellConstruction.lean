/- Reading edition
Defines rounded cells obtained by scaling, translating and truncating an opposite pair,
proves their existence and cancellation properties, distance bounds to the original pair,
gluing of cell families, and shifts.
-/

module

public import P.PrimeCoordinates.G.GradedPieceDecompositionOfSplitSubobjects
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

structure IsRoundedCell (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : LocalModels.CellDecomposition M) : Prop where
  of_equiv2 : Filtration2.IsOpposite n n'
  range : c.R = R
  z : c.z = normalizeTrunc R ((κ • n).translate2 θ)
  cellSplit_transport : ∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S
theorem exists_roundedCell {n n' : M.F} (h : Filtration2.IsOpposite n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, IsRoundedCell n n' κ θ R c := by
  obtain ⟨c, hR, hz, hk⟩ := exists_cellDecomposition h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem primePowerCell_spec (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : Filtration2.IsOpposite n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : IsRoundedCell n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (primePowerCell p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (exists_cellDecomposition h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem map_normalizeTrunc_smul_translate (f : M.Sub Unit →o N.Sub Unit) (hWitness ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : Filtration2.map2 f hWitness ht (normalizeTrunc R ((κ • n).translate2 θ)) =
      normalizeTrunc R ((κ • Filtration2.map2 f hWitness ht n).translate2 θ) := by
  rw [normalizeTrunc, normalizeTrunc, ← Filtration2.map_smul2]
  ext a
  simp only [Filtration2.step_map, Filtration2.step_discretize, Filtration2.step_truncate, Filtration2.step_translate, apply_ite f, ht,
    Filtration2.map_bot_of_val_eq f hWitness]
namespace IsRoundedCell
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : LocalModels.CellDecomposition M} (h : IsRoundedCell n n' κ θ R c)
include h
theorem eval_pairing_cancels {x} (hx : Filtration2.CancelsOnSteps n n' x) : Filtration2.CancelsOnSteps c.z c.z' x := fun a => h.cellSplit_transport _ (hx a)
theorem admissibleMultiplicityFamilies : Filtration2.CancelsOnSteps n n' c.z ∧ Filtration2.CancelsOnSteps n n' c.z' :=
  h.of_equiv2.compatible_pairs_swap c.of_equiv2 (h.eval_pairing_cancels h.of_equiv2.compatible_left) (h.eval_pairing_cancels h.of_equiv2.compatible_right)
theorem cancels_cell_of_cancels {u u'} (hu : Filtration2.IsOpposite u u') (h₁ : Filtration2.CancelsOnSteps u u' n) (h₂ : Filtration2.CancelsOnSteps u u' n') :
    Filtration2.CancelsOnSteps u u' c.z ∧ Filtration2.CancelsOnSteps u u' c.z' :=
  (fun k => hu.compatible_pairs_swap c.of_equiv2 (h.eval_pairing_cancels k.1) (h.eval_pairing_cancels k.2)) (h.of_equiv2.compatible_pairs_swap hu h₁ h₂)
theorem zPrime_eq_of_isOpposite {y} (hy : Filtration2.IsOpposite c.z y) (hk : Filtration2.CancelsOnSteps n n' y) : c.z' = y :=
  (c.of_equiv2.eq_of_compatible_opposite hy (h.eval_pairing_cancels hk)).symm
theorem step_trichotomy (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem dist_le2 (hM : M.mass2 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncate2 ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncate2 ϱ) + 2 / κ := by
  have hm : AuxiliaryTheory.mass2 (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).translate2 θ).truncate2 R) ≤ 1 := by
    have := Filtration2.dist_discretize_le (θ := 0) one_pos (((κ • n).translate2 θ).truncate2 R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← normalizeTrunc, ← h.z] at this
  have hc : (κ • n).truncate2 R = κ • n.truncate2 ϱ := by rw [hR, Filtration2.truncate_smul hκ]
  have l := (Filtration2.lipschitz_truncate (L := M.Sub Unit) R).dist_le_mul ((κ • n).translate2 θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).translate2 θ).truncate2 R) ((κ • n).truncate2 R) (κ • n)
  rw [NNReal.coe_one, one_mul, Filtration2.dist_translate_self hm, hc] at l
  rw [hc, MetricCone.dist_smul_smul] at t
  refine ⟨?_, ((c.of_equiv2.smul κ⁻¹).dist_eq2 h.of_equiv2 (h.of_equiv2.compatible_smul h.admissibleMultiplicityFamilies.2 κ⁻¹)
    fun a => (h.eval_pairing_cancels h.of_equiv2.compatible_left a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, MetricCone.dist_smul_smul, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.truncate2 ϱ) n] at this
    linarith
end IsRoundedCell

section PrimePowerSteps
variable (e : LocalModels.CellDecomposition M) {x : ℤ → M.F} {R : ℕ}
private theorem exists_glued_step (hx : ∀ m, IsIntegerStep (x m) R) : ∃ y : M.F, IsIntegerStep y R ∧
    Filtration2.CancelsOnSteps e.z e.z' y ∧ ∀ m t, y.step t ⊓ gradedPiece e m = (x m).step t ⊓ gradedPiece e m := by
  set s : ℝ → M.Sub Unit := fun a => (pieceRange e).sup fun m => gradedPiece e m ⊓ (x m).step a
  have hValStepEqSum : ∀ a, val (s a) = ∑ m ∈ pieceRange e, val (gradedPiece e m ⊓ (x m).step a) :=
    fun a => val_finset_sup2 _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (sup_gradedPiece_eq_top e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨Filtration2.of_dist_le2 s (Filtration2.isFiltration_of_val_bounds (fun j : pieceRange e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => isCellSplit_finset_sup2 (pieceRange e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (pieceRange e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [hValStepEqSum, hValStepEqSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => ValuedLattice.val_inf_sub_le_of_le _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (pieceRange e) fun m => val ((x m).step a)]
    rw [hValStepEqSum]
    exact Finset.sum_le_sum fun m _ => ValuedLattice.val_mono inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ pieceRange e) =>
      ValuedLattice.val_inf_sub_le_of_le (gradedPiece e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← hValStepEqSum] at this
    simp only [inf_top_eq] at this
    rw [← val_finset_sup2 _ fun _ => le_rfl, sup_gradedPiece_eq_top] at this
    simp only [Finset.sum_coe_sort (pieceRange e) fun m => mass2 (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [finset_sup_inf_piece (pieceRange e) (A := fun m => gradedPiece e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [gradedPiece_eq_bot_of_not_mem hm, inf_bot_eq]
theorem exists_glued_cell (cs : ℤ → LocalModels.CellDecomposition M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, Filtration2.CancelsOnSteps e.z e.z' (cs m).z ∧ Filtration2.CancelsOnSteps e.z e.z' (cs m).z') :
    ∃ c, GluedAlongPieces e c cs := by
  obtain ⟨y, hy, hGenericFiberMap, hGenericFiberProp2⟩ := exists_glued_step e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hGenericFiberProp⟩ := exists_glued_step e fun m => (cs m).boundedBy_dual.mono (hR m)
  have of_equiv2 : Filtration2.IsOpposite y y' := by
    refine Filtration2.opposite_of_disjoint_steps (fun a b hab => ?_) ?_
    · refine eq_of_pieces_eq (e.of_equiv2.isCellSplit_sup_inf (hGenericFiberMap a) (ky' b)).2 (Filtration2.isCellSplit_bot _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, hGenericFiberProp2, hGenericFiberProp, ← inf_inf_distrib_right,
        (cs m).of_equiv2.step_inf hab, bot_inf_eq]
    · rw [← Filtration2.inner_indicator_top, ← Filtration2.inner_indicator_top, gram_indicator_eq_sum_pieces e.of_equiv2.isCellSplit_top hGenericFiberMap,
        gram_indicator_eq_sum_pieces e.of_equiv2.isCellSplit_top ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have hEquivAtM := (cs m).of_equiv2.compatible_pairs_swap e.of_equiv2 (hk m).1 (hk m).2
      rw [top_inf_eq, gram_indicator_congr (hGenericFiberProp2 m), gram_indicator_congr (hGenericFiberProp m)]
      exact piece_isCellSplit_of_cancels (cs m).of_equiv2 hEquivAtM.1 hEquivAtM.2 m
  exact ⟨⟨y, y', R, of_equiv2, hy⟩, ⟨hGenericFiberMap, ky'⟩, fun m t => ⟨hGenericFiberProp2 m t, hGenericFiberProp m t⟩⟩
end PrimePowerSteps
def shiftCell (c : LocalModels.CellDecomposition M) (k : ℤ) : LocalModels.CellDecomposition M :=
  ⟨c.z.translate2 k, c.z'.translate2 (-k), c.R + k.natAbs, c.of_equiv2.translate2 k, c.int.translate2 k⟩
theorem shiftCell_cancels {c : LocalModels.CellDecomposition M} {n n' : M.F}
    (h : Filtration2.CancelsOnSteps n n' c.z ∧ Filtration2.CancelsOnSteps n n' c.z') (k : ℤ) :
    Filtration2.CancelsOnSteps n n' (shiftCell c k).z ∧ Filtration2.CancelsOnSteps n n' (shiftCell c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end AuxiliaryTheory.PrimeCoordinates
