/- Reading edition
Studies coordinate points of equivariant filtration pairs indexed by projective points.
Shows that every coordinate has squared norm equal to half the base squared norm, proves
transitivity under finitary GL, and gives pairing formulas.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperationsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem exists_two_other_projective_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem GroupAction2.dist_to_filtration {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (x y : M.F) :
    dist (a.toFiltration3 g x) (a.toFiltration3 g y) = dist x y := (isometry_mapFiltration _ _).dist_eq x y

namespace EquivariantFiltrationPair
variable {X Y : EquivariantFiltrationPair a}
theorem action_coordinate_formula (X : EquivariantFiltrationPair a) (g : finitaryGL p) (s) :
    a.toFiltration3 g (X.coordinateSetoid s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (projectiveVector s)) ⊞₂ X.H (dualAction g (projectiveForm2 s))) := by
  rw [dualAction, ← X.F_equivariant2 g _ (projective_vector_ne_zero s), ← X.H_equivariant g _ (admissible_projectiveForm s)]
  simp only [coordinateSetoid, GroupAction2.toFiltration3, isoTransfer_smul, isoTransfer_add]

theorem exists_action_map_coordinate (s s' : OnePoint (ZMod p)) :
    ∃ g : finitaryGL p, ∀ X : EquivariantFiltrationPair a, a.toFiltration3 g (X.coordinateSetoid s) = X.coordinateSetoid s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_projective_points s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := finitaryGL.exists_lift_projective_triple h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, hWitness⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [action_coordinate_formula, coordinateSetoid, hWitness, hf, X.F_smul_weight r _ hr, X.H_smul_weight r' _ hr', hs]⟩

theorem dist_coordinate_eq (X Y : EquivariantFiltrationPair a) (s s') :
    dist (X.coordinateSetoid s) (Y.coordinateSetoid s) = dist (X.coordinateSetoid s') (Y.coordinateSetoid s') := by
  obtain ⟨g, hg⟩ := exists_action_map_coordinate (a := a) s s'
  rw [← hg X, ← hg Y, GroupAction2.dist_to_filtration]

theorem norm_coordinate_sq_eq_half (X : EquivariantFiltrationPair a) (s) : norm2 (X.coordinateSetoid s) ^ 2 = norm2 (X.f 0) ^ 2 / 2 := by
  classical simpa [inner_self, pairing4] using (compatible_refl X).gram_projective_midpoints s s

theorem norm_coordinate_eq (X : EquivariantFiltrationPair a) (s s') : norm2 (X.coordinateSetoid s) = norm2 (X.coordinateSetoid s') := by
  rw [← pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero, norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half]

theorem Compatible3.gram_coordinate_same (h : Compatible3 X Y) (s) : pairing2 (X.coordinateSetoid s) (Y.coordinateSetoid s) = pairing4 X Y / 2 := by
  classical simpa using h.gram_projective_midpoints s s

theorem Compatible3.gram_coordinate_eq_zero (h : Compatible3 X Y) (h0 : pairing4 X Y = 0) (s t) :
    pairing2 (X.coordinateSetoid s) (Y.coordinateSetoid t) = 0 := by classical simp [h.gram_projective_midpoints s t, h0]

theorem norm_V_sq (X : EquivariantFiltrationPair a) : norm2 X.V ^ 2 = 2 * norm2 (X.f 0) ^ 2 := by
  rw [V, normOf_box_sq, X.gram_F_F_eq_zero, X.norm_from_zero_filtration_eq (e_ne_zero2 1)]; ring

theorem gram_coordinate_vertical_eq_zero (X : EquivariantFiltrationPair a) (s) : pairing2 (X.coordinateSetoid s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := normOf_box_sq (X.coordinateSetoid s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.midpoint_box_half_plane s).1, X.norm_from_zero_filtration_eq (projective_vector_ne_zero s), norm_coordinate_sq_eq_half, normOf_smul, mul_pow, norm_V_sq] at h
  push_cast at h; linarith

theorem dist_coordinate_le_average (X Y : EquivariantFiltrationPair a) (s) :
    dist (X.coordinateSetoid s) (Y.coordinateSetoid s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← GroupAction2.dist_to_filtration a (swapCoords p 0 1) (X.f 0), X.F_equivariant2 _ _ (e_ne_zero2 0), Y.F_equivariant2 _ _ (e_ne_zero2 0)]
    simp [swapCoords]
  have h := dist_box_eq_of_compatible (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_coordinate_eq X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [MetricCone.dist_smul_smul]; push_cast; linarith

theorem exists_action_upper_companion_coords (ι : ℕ ↪ ℕ) :
    ∃ g : finitaryGL p, ∀ (X : EquivariantFiltrationPair a) s, (X.upper_companion ι).coordinateSetoid s = a.toFiltration3 g (X.coordinateSetoid s) := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![e p (ι 0), e p (ι 1)] ![coordForm2 p (ι 0), coordForm2 p (ι 1)]
    (fun i => by fin_cases i <;> exact admissible_coordForm _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have hWitness : g.1 (projectiveVector s) = embedVector ι (projectiveVector s) := by
    cases s using OnePoint.rec <;> simp [projectiveVector, hg]
  have hf : dualAction g (projectiveForm2 s) = embedForm ι (projectiveForm2 s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (embedForm_coordForm ι 0).symm
    | coe c =>
      change c • dualAction g (coordForm2 p 0) - dualAction g (coordForm2 p 1) =
        c • embedForm ι (coordForm2 p 0) - embedForm ι (coordForm2 p 1)
      simp [hg]
  rw [action_coordinate_formula, hWitness, hf]; rfl

end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
