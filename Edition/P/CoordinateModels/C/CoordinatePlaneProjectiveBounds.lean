/- Reading edition
Computes log indices for coordinatePlane and skewLattice. For a modular embedding,
uses complementarity and cancellation to bound two limit norm squares by (8m+5)κ.
-/

module
public import P.CoordinateModels.M.ModularEmbeddingConsequences
public import P.CoordinateModels.C.ConeMidpointsAndThreePointLimits

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] (g : LinearGroup p m)

abbrev coordinatePlane : Condition p m := .span _ {PrimeCoordinates.basisImage g 0, PrimeCoordinates.basisImage g 1}

theorem coordinatePlane_fg : (coordinatePlane g).FG := by
  rw [coordinatePlane, span_two_eq_diagonal]
  exact diagonal_fg g _
theorem isCompl_coordinatePlane_tail : IsCompl (coordinatePlane g) (tailCoordinateSpan g 2) := by
  convert isCompl_diagonal_tail g 2 using 1
  rw [coordinatePlane, span_two_eq_diagonal]
  exact congrArg (diagonal2 g) (funext fun l => by fin_cases l <;> rfl)
theorem logIndex_coordinatePlane_bot : logRelIndex (coordinatePlane g) ⊥ = 2 * m + 2 := by
  rw [coordinatePlane, span_two_eq_diagonal, logIndex_diagonal (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem slopeLine_le_coordinatePlane (s : ZMod (p ^ (m + 1))) : (.span _ {PrimeCoordinates.basisImage g 0 + s • PrimeCoordinates.basisImage g 1} : Condition p m) ≤ coordinatePlane g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem slopeBlock_le_coordinatePlane (s) : skewLattice g s ≤ coordinatePlane g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem slopeBlock_fg2 (s) : (skewLattice g s).FG := fg_of_le (coordinatePlane_fg g) (slopeBlock_le_coordinatePlane g s)
theorem logIndex_slopeBlock_bot (s) : logRelIndex (skewLattice g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_shear_diagonal g s
  rw [e, logIndex_diagonal (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem isCompl_slopeLine_hyp_zero (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {PrimeCoordinates.basisImage g 0 + s • PrimeCoordinates.basisImage g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := exists_shear_diagonal g s
  have hHypZeroEq : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ hHypZeroEq ▸ isCompl_span_hyp g' 0
omit [Fact p.Prime] in
theorem tail_two_le_hyp_zero : tailCoordinateSpan g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem codisjoint_hyp_zero_coordinatePlane : Codisjoint (hyp g 0) (coordinatePlane g) :=
  (isCompl_span_hyp g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem hyp_zero_inf_coordinatePlane : hyp g 0 ⊓ coordinatePlane g = .span _ {PrimeCoordinates.basisImage g 1} := by
  have le : (.span _ {PrimeCoordinates.basisImage g 1} : Condition p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [coordinatePlane, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (isCompl_span_hyp g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsModularEmbedding m κ ζ)
include h

theorem norm_plane_box_slopeBlock_sq (s) : norm2 (ζ (coordinatePlane g) ⊞₂ ζ (skewLattice g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [normOf_box_sq, h.normSq_zeta (coordinatePlane_fg g), h.normSq_zeta (slopeBlock_fg2 g s), h.gram_fg_fg _ _ (coordinatePlane_fg g) (slopeBlock_fg2 g s),
    inf_eq_right.2 (slopeBlock_le_coordinatePlane g s), logIndex_coordinatePlane_bot, logIndex_slopeBlock_bot]
  ring
theorem secondLine_eq_hyp_box_plane : ζ (.span _ {PrimeCoordinates.basisImage g 1}) = ζ (hyp g 0) ⊞₂ ζ (coordinatePlane g) := by
  rw [h.zeta_inf_of_codisjoint (.inr (cofinite_hyp g 0)) (.inl (coordinatePlane_fg g)) (codisjoint_hyp_zero_coordinatePlane g), hyp_zero_inf_coordinatePlane]
theorem opposite_coordinatePlane_tail : Filtration2.IsOpposite (ζ (coordinatePlane g)) (ζ (tailCoordinateSpan g 2)) :=
  h.isOpposite_of_isCompl (.inl (coordinatePlane_fg g)) (.inr (cofinite_tail g 2)) (isCompl_coordinatePlane_tail g)
theorem opposite_slopeLine_hyp_zero (s : ZMod (p ^ (m + 1))) : Filtration2.IsOpposite (ζ (.span _ {PrimeCoordinates.basisImage g 0 + s • PrimeCoordinates.basisImage g 1})) (ζ (hyp g 0)) :=
  h.isOpposite_of_isCompl (.inl (Submodule.fg_span_singleton _)) (.inr (cofinite_hyp g 0)) (isCompl_slopeLine_hyp_zero g s)
theorem cancels_of_le_coordinatePlane {N : Condition p m} (le : N ≤ coordinatePlane g) : Filtration2.CancelsOnSteps (ζ (coordinatePlane g)) (ζ (tailCoordinateSpan g 2)) (ζ N) :=
  h.cancels_of_le_either (coordinatePlane_fg g) (cofinite_tail g 2) (isCompl_coordinatePlane_tail g) (.inl (fg_of_le (coordinatePlane_fg g) le)) (.inl le)
theorem cancels_hyp_zero : Filtration2.CancelsOnSteps (ζ (coordinatePlane g)) (ζ (tailCoordinateSpan g 2)) (ζ (hyp g 0)) :=
  h.cancels_of_ge_either (coordinatePlane_fg g) (cofinite_tail g 2) (isCompl_coordinatePlane_tail g) (.inr (cofinite_hyp g 0)) (.inr (tail_two_le_hyp_zero g))

theorem norm_limit_slopeBlock_one_sq_le :
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have hOppLine := opposite_slopeLine_hyp_zero g h 0
  have hCancelsLine := cancels_of_le_coordinatePlane g h (slopeLine_le_coordinatePlane g 0)
  rw [zero_smul, add_zero] at hOppLine hCancelsLine
  rw [secondLine_eq_hyp_box_plane g h, ← norm_plane_box_slopeBlock_sq g h 1]
  exact pow_le_pow_left₀ (normOf_nonneg _)
    (norm_limit_le_of_opposite_first (opposite_coordinatePlane_tail g h) hCancelsLine (cancels_of_le_coordinatePlane g h (slopeBlock_le_coordinatePlane g 1)) (cancels_hyp_zero g h) hOppLine) 2

theorem norm_limit_slopeBlock_zero_sq_le :
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.basisImage g 0 + PrimeCoordinates.basisImage g 1})) (ζ (.span _ {PrimeCoordinates.basisImage g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have hOppLine := opposite_slopeLine_hyp_zero g h 1
  have hCancelsLine := cancels_of_le_coordinatePlane g h (slopeLine_le_coordinatePlane g 1)
  rw [one_smul] at hOppLine hCancelsLine
  rw [secondLine_eq_hyp_box_plane g h, ← norm_plane_box_slopeBlock_sq g h 0]
  exact pow_le_pow_left₀ (normOf_nonneg _)
    (norm_limit_le_of_opposite_second (opposite_coordinatePlane_tail g h) (cancels_of_le_coordinatePlane g h (slopeBlock_le_coordinatePlane g 0)) hCancelsLine (cancels_hyp_zero g h) hOppLine) 2

end AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
