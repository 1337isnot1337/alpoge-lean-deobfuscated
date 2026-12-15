/- Reading edition
Describes projective vectors and incident lines over prime fields, their behaviour under
finitary linear maps and coordinate swaps, and computes orthogonality and Gram pairings
for the associated filtration pair family.
-/

module

public import P.PrimeCoordinates.I.IncidentLinesAndPrimeFieldInterpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace Analytic4
def projectiveCombination (u w : CoordSpace p) (s : OnePoint (ZMod p)) : CoordSpace p := s.elim w fun t => u + t • w
theorem incident_line_eq_matrix_pair (v : CoordSpace p) : incidentLine v = projectiveCombination (e p 0) (embedVector succEmbedding v) := by
  funext s; cases s <;> rfl
theorem projective_vector_eq_basis_combination : projectiveVector = projectiveCombination (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem incident_line_basis_zero : incidentLine (e p 0) = projectiveVector := by funext s; cases s <;> simp [incidentLine, projectiveVector]
theorem standard_line_zero : projectiveVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveVector]
theorem map_matrix_pair (g : finitaryGL p) (u w : CoordSpace p) (s) :
    g.1 (projectiveCombination u w s) = projectiveCombination (g.1 u) (g.1 w) s := by
  cases s <;> simp [projectiveCombination]
theorem shifted_vector_coord_zero (v : CoordSpace p) : coordForm2 p 0 (embedVector succEmbedding v) = 0 := by
  simp only [coordForm2, embedVector, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [succEmbedding])
theorem incident_line_ne_zero {v : CoordSpace p} (hWitness : v ≠ 0) (s) : incidentLine v s ≠ 0 := by
  cases s with
  | infty => exact fun h => hWitness (up_injective succEmbedding (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [incidentLine, shifted_vector_coord_zero] using congrArg (coordForm2 p 0) h
theorem exists_map_basis_zero_of_coord_one {u : CoordSpace p} {i : ℕ} (h : coordForm2 p i u = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (n := 1) ![u] ![coordForm2 p i]
    (fun j => by fin_cases j; exact admissible_coordForm i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem exists_map_basis_zero_standard_line (s : OnePoint (ZMod p)) : ∃ g : finitaryGL p, g.1 (e p 0) = projectiveVector s := by
  cases s with
  | infty => exact exists_map_basis_zero_of_coord_one (i := 1) (by simp [projectiveVector])
  | coe t => exact exists_map_basis_zero_of_coord_one (i := 0) (by simp [projectiveVector])
theorem exists_map_basis_pair_of_coords {u w : CoordSpace p} {i k : ℕ} (h₁ : coordForm2 p i u = 1) (h₂ : coordForm2 p i w = 0)
    (h₃ : coordForm2 p k u = 0) (h₄ : coordForm2 p k w = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (n := 2) ![u, w] ![coordForm2 p i, coordForm2 p k]
    (fun j => by fin_cases j <;> exact admissible_coordForm _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem zero_not_mem_range_succ : (0 : ℕ) ∉ Set.range succEmbedding := by
  rintro ⟨n, hn⟩; simp at hn
theorem shift_action_incident_line (g : finitaryGL p) (v : CoordSpace p) (s) :
    (reindexHom p succEmbedding g).1 (incidentLine v s) = incidentLine (g.1 v) s := by
  cases s <;> simp [incidentLine, reindexHom_embedVector, reindexHom_e_of_notMem_range succEmbedding g zero_not_mem_range_succ]
theorem exists_two_other_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem exists_projective_scaling {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem exists_projective_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem exists_move_weighted_copies (s : OnePoint (ZMod p)) : ∃ (g : finitaryGL p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : EquivariantFiltrationPair a) c, a.toFiltration3 g (Y.F (projectiveVector c)) = Y.F (projectiveVector (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_points ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_points s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := finitaryGL.exists_lift_projective_triple h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, hRepEq⟩ := (hg c).1
  rw [Y.F_equivariant2 g _ (projective_vector_ne_zero c), hRepEq, Y.F_smul_weight r _ hr, hπ]
variable (X : EquivariantFiltrationPair a)
theorem shift_action_f_zero (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) (X.f 0) = X.f 0 := by
  rw [X.F_equivariant2 _ _ (e_ne_zero2 0), reindexHom_e_of_notMem_range succEmbedding g zero_not_mem_range_succ]
theorem shift_action_h_zero (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) (X.h 0) = X.h 0 :=
  (X.H_equivariant _ _ (admissible_coordForm 0)).trans (congrArg X.H (reindexHom_fix_coordForm_off_range succEmbedding g zero_not_mem_range_succ))
theorem swap_action_f (i k n : ℕ) : a.toFiltration3 (swapCoords p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.F_equivariant2 _ _ (e_ne_zero2 n)).trans (congrArg X.F (ofFinitaryPerm_e _ _ n))
theorem swap_action_h (i k n : ℕ) : a.toFiltration3 (swapCoords p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.H_equivariant _ _ (admissible_coordForm n)).trans (congrArg X.H (dualAction_ofFinitaryPerm_coordForm _ _ n))
theorem incident_line_smul_reparam {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : CoordSpace p) (s) :
    X.F (incidentLine (r • v) s) = X.F (incidentLine v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [incidentLine, map_smul] using X.F_smul_weight r _ hr
  | coe t => rw [h₂ t]; simp only [incidentLine, map_smul, _root_.smul_smul, mul_comm t r]
private theorem swapCoords_projectiveVector_neg (s : ZMod p) :
    (swapCoords p 0 1).1 (formToVector (projectiveForm2 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • projectiveVector ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : projectiveForm2 (s : OnePoint (ZMod p)) = vectorToForm (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [vectorToForm_add, vectorToForm_smul, vectorToForm_smul, vectorToForm_e, vectorToForm_e]
    simp only [projectiveForm2, neg_one_smul, sub_eq_add_neg]
  have hBasisCombinationNeZero : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : CoordSpace p => v 1) h
  rw [hw, formToVector_vectorToForm hBasisCombinationNeZero]
  simp only [swapCoords, map_add, map_smul, ofFinitaryPerm_e, Equiv.swap_apply_left, Equiv.swap_apply_right,
    projectiveVector]
  module
private theorem swapCoords_dual_projectiveVector_neg (s : ZMod p) :
    dualAction (swapCoords p 0 1) (vectorToForm (projectiveVector (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • projectiveForm2 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hWitness : vectorToForm (projectiveVector (s : OnePoint (ZMod p))) = coordForm2 p 0 + s • coordForm2 p 1 := by
    simp only [projectiveVector, vectorToForm_add, vectorToForm_smul, vectorToForm_e]
  rw [hWitness]
  simp only [dualAction, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := dualAction_ofFinitaryPerm_coordForm (p := p) (Equiv.swap 0 1) (eventually_swap_eq_self2 0 1) 0
  have h1 := dualAction_ofFinitaryPerm_coordForm (p := p) (Equiv.swap 0 1) (eventually_swap_eq_self2 0 1) 1
  simp only [dualAction, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [swapCoords, h0, h1, projectiveForm2]
  module
theorem swap_dual_line_neg_reparam {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.toFiltration3 (swapCoords p 0 1) (X.dualValuation.coordinateSetoid s) = X.coordinateSetoid (γ • s) := by
  have hSwapScaledSum : ∀ (x y : M.F) (t : ℝ≥0), a.toFiltration3 (swapCoords p 0 1) (t • (x ⊞₂ y)) =
      t • (a.toFiltration3 (swapCoords p 0 1) x ⊞₂ a.toFiltration3 (swapCoords p 0 1) y) := by
    intros; simp only [GroupAction2.toFiltration3, isoTransfer_smul, isoTransfer_add]
  have hSwapH : ∀ φ, IsAdmissibleForm p φ →
      a.toFiltration3 (swapCoords p 0 1) (X.H φ) = X.H (dualAction (swapCoords p 0 1) φ) := fun φ hφ => X.H_equivariant _ φ hφ
  simp only [EquivariantFiltrationPair.coordinateSetoid]
  rw [dual_F X, dual_H X (admissible_projectiveForm s), hSwapScaledSum, hSwapH _ (admissible_vectorToForm (projective_vector_ne_zero s)),
    X.F_equivariant2 _ _ (formToVector_ne_zero (admissible_projectiveForm s)), box_comm]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, projectiveForm2, projectiveVector, formToVector_coordForm, vectorToForm_e, swapCoords, ofFinitaryPerm_e, dualAction_ofFinitaryPerm_coordForm,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, swapCoords_projectiveVector_neg, swapCoords_dual_projectiveVector_neg, X.F_smul_weight _ _ (by simp),
      X.H_smul_weight _ _ (by simp)]
theorem compatible_zero_f (i : ℕ) : X.cancelsAt 0 (X.f i) := by
  refine X.compatible_refl.cancelsOnSteps_F (admissible_coordForm 0) (by simp) (e_ne_zero2 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [coordForm_e, Ne.symm hi])
theorem compatible_zero_h (i : ℕ) : X.cancelsAt 0 (X.h i) := by
  refine X.compatible_refl.cancelsOnSteps_H (admissible_coordForm 0) (by simp) (admissible_coordForm i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [coordForm_e, hi])
theorem orthogonal_zero_pair_f (i : ℕ) : Orthogonal2 (X.f 0) (X.h 0) (X.f i) := X.of_equiv2.compatible_iff_params_ok.1 (compatible_zero_f X i)
theorem orthogonal_zero_pair_h (i : ℕ) : Orthogonal2 (X.f 0) (X.h 0) (X.h i) := X.of_equiv2.compatible_iff_params_ok.1 (compatible_zero_h X i)
theorem compatible_zero_vector_sum : X.cancelsAt 0 X.V := X.of_equiv2.compatible_box (compatible_zero_f X 0) (compatible_zero_f X 1)
theorem compatible_zero_dual_sum : X.cancelsAt 0 X.V' := X.of_equiv2.compatible_box (compatible_zero_h X 0) (compatible_zero_h X 1)
theorem cancels_on_steps_standard_line (s) : Filtration2.CancelsOnSteps X.V X.V' (X.F (projectiveVector s)) := (X.compatible_refl.cancels_plane_projective_values s).2.1
theorem orthogonal_sum_pair_f_zero : Orthogonal2 X.V X.V' (X.f 0) :=
  X.opposite_V.compatible_iff_params_ok.1 (by simpa only [standard_line_zero] using cancels_on_steps_standard_line X (0 : ZMod p))
theorem orthogonal_sum_pair_h_zero : Orthogonal2 X.V X.V' (X.h 0) :=
  X.opposite_V.compatible_iff_params_ok.1 (X.compatible_refl.cancels_plane_projective_values OnePoint.infty).2.2
theorem f_one_eq_h_zero_box_vector_sum : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.of_equiv2.box_opposite_cancel (compatible_zero_f X 1)
  rw [box_comm (X.f 1) (X.f 0), box_comm (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem h_one_eq_f_zero_box_dual_sum : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.of_equiv2.symm.box_opposite_cancel (compatible_zero_h X 1).symm
  rw [box_comm (X.h 1) (X.h 0), box_comm (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem normFromZero_V_sq : norm2 X.V ^ 2 = 2 * norm2 (X.f 0) ^ 2 := by
  rw [EquivariantFiltrationPair.V, normOf_box_sq, X.norm_from_zero_filtration_eq (e_ne_zero2 1), X.gram_F_F_eq_zero]
  ring
theorem gram_vector_sum_line_eq_zero (s) : pairing2 X.V (X.coordinateSetoid s) = 0 := by
  classical
  have h := congrArg (fun x => norm2 x ^ 2) (X.midpoint_box_half_plane s).1
  have hl : pairing2 (X.coordinateSetoid s) (X.coordinateSetoid s) = pairing4 X X / 2 := by simpa using X.compatible_refl.gram_projective_midpoints s s
  simp only [normOf_box_sq, normOf_smul, X.norm_from_zero_filtration_eq (projective_vector_ne_zero s), inner_smul_right2, mul_pow,
    normFromZero_V_sq] at h
  rw [inner_self, pairing4, inner_self] at hl
  rw [inner_comm]
  push_cast at h
  linarith
theorem gram_standard_line_vector_sum (s) : pairing2 (X.F (projectiveVector s)) X.V = norm2 (X.f 0) ^ 2 := by
  have hV := X.opposite_V.smul (1 / 2 : ℝ≥0)
  have hx := X.opposite_V.compatible_smul_pair (X.compatible_refl.cancels_plane_projective_values s).1 (1 / 2 : ℝ≥0)
  have hz := X.opposite_V.compatible_smul_pair X.opposite_V.compatible_left (1 / 2 : ℝ≥0)
  rw [← (X.midpoint_box_half_plane s).1, inner_comm, hV.inner_box_left_of_compatible hx hz, gram_vector_sum_line_eq_zero, inner_smul_right2, inner_self, normFromZero_V_sq]
  push_cast
  ring
theorem gram_standard_line_f_two_eq_zero (s) : pairing2 (X.F (projectiveVector s)) (X.f 2) = 0 := by
  refine X.compatible_refl.gram_F_F_of_linearIndependent (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • projectiveVector s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : projectiveVector s 2 = 0 := by cases s <;> simp [projectiveVector, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [projective_vector_ne_zero s] using h, rfl⟩
theorem gram_standard_line_h_two_eq_zero (s) : pairing2 (X.F (projectiveVector s)) (X.h 2) = 0 := by
  rw [X.compatible_refl.gram_F_H_of_ne_zero (admissible_coordForm 2) (projective_vector_ne_zero s)]
  have hs : coordForm2 p 2 (projectiveVector s) = 0 := by cases s <;> simp [projectiveVector, coordForm_e]
  simp [hs]

end Analytic4
end AuxiliaryTheory.PrimeCoordinates
