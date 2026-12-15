/- Reading edition
Collects basic facts about points of the projective line over ZMod p, transitivity of the
finitary linear group on distinct triples, and Gram identities for compatible pairs, then
defines the mixed box constant condition.
-/

module
public import P.PrimeCoordinates.E.EquivariantFiltrationPairCoordinates
public import P.Auxiliary.O.OrthogonalBoxCommutation
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  {X Y Z : EquivariantFiltrationPair a}

theorem projective_zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) :=
  fun h => zero_ne_one (OnePoint.coe_injective h)
theorem projective_infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
  (OnePoint.coe_ne_infty _).symm
theorem standard_line_zero : projectiveVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveVector]
theorem projectiveVector_one : projectiveVector ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [projectiveVector]
theorem projectiveForm_one2 : projectiveForm2 ((1 : ZMod p) : OnePoint (ZMod p)) = coordForm2 p 0 - coordForm2 p 1 := by
  simp [projectiveForm2]
theorem H_projectiveForm_zero (X : EquivariantFiltrationPair a) :
    X.H (projectiveForm2 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  simpa [projectiveForm2] using X.H_smul_weight (-1) (coordForm2 p 1) (neg_ne_zero.2 one_ne_zero)
theorem exists_gl_map_projective_triple {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : finitaryGL p, ∀ X : EquivariantFiltrationPair a,
      a.toFiltration3 g (X.coordinateSetoid s) = X.coordinateSetoid s' ∧ a.toFiltration3 g (X.coordinateSetoid t) = X.coordinateSetoid t' ∧
        a.toFiltration3 g (X.coordinateSetoid u) = X.coordinateSetoid u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, hg⟩ := finitaryGL.exists_lift_projective_triple h₁ h₂ h₃ h₁' h₂' h₃'
  have mv : ∀ (X : EquivariantFiltrationPair a) c, a.toFiltration3 g (X.coordinateSetoid c) = X.coordinateSetoid (π c) := fun X c => by
    obtain ⟨⟨r, hr, hREq⟩, r', hr', hφ⟩ := hg c
    rw [X.action_coordinate_formula, hREq, hφ, X.F_smul_weight r _ hr, X.H_smul_weight r' _ hr', coordinateSetoid]
  exact ⟨g, fun X => ⟨by rw [mv, hs], by rw [mv, ht], by rw [mv, hu]⟩⟩
theorem transfer_add_of_inner_eq (g : finitaryGL p) (x y : M.F) : a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y :=
  isoTransfer_add _ _ x y
theorem gram_to_filtration_action (g : finitaryGL p) (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y

theorem gram_distinct_coordinates (h : Compatible3 X Y) {s t} (hst : s ≠ t) : pairing2 (X.coordinateSetoid s) (Y.coordinateSetoid t) = -pairing4 X Y / 2 := by
  classical
  simp [h.gram_projective_midpoints, hst]
theorem orthogonal_of_distinct_coordinates (h : Compatible3 X Y) {s t} (hst : s ≠ t) : Orthogonal2 (Y.coordinateSetoid s) (Y.coordinateSetoid t) (X.coordinateSetoid s) :=
  (Y.opposite_projective_midpoints hst).compatible_iff_params_ok.1 (h.cancels_projective_midpoints hst).1
theorem orthogonal_projective_pair_right (h : Compatible3 X Y) {s t} (hst : s ≠ t) : Orthogonal2 (Y.coordinateSetoid s) (Y.coordinateSetoid t) (X.coordinateSetoid t) :=
  (Y.opposite_projective_midpoints hst).compatible_iff_params_ok.1 (h.cancels_projective_midpoints hst).2
theorem box_projective_pair_cancel (h : Compatible3 Z X) {s t} (hst : s ≠ t) :
    Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t ⊞₂ X.coordinateSetoid s = Z.coordinateSetoid s :=
  Orthogonal2.field_point_ext_of_base_change (X.opposite_projective_midpoints hst.symm) (orthogonal_projective_pair_right h hst.symm)
theorem gram_mixed_box_eq_pairing_sub (h : Compatible3 Z X) {s t} (hst : s ≠ t) :
    pairing2 (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t) (X.coordinateSetoid s) = (pairing4 Z X - pairing4 X X) / 2 := by
  rw [inner_comm, Orthogonal2.inner_box_left_of_compatible (X.opposite_projective_midpoints hst.symm) (orthogonal_projective_pair_right h hst.symm)
    (compatible_self_of_box_eq_zero (X.opposite_projective_midpoints hst)).symm, inner_comm (X.coordinateSetoid s) (Z.coordinateSetoid s), h.gram_coordinate_same,
    gram_distinct_coordinates X.compatible_refl hst]
  ring
def MixedBoxConstant (Z X : EquivariantFiltrationPair a) : Prop :=
  ∀ s t u, s ≠ t → s ≠ u → Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t = Z.coordinateSetoid s ⊞₂ X.coordinateSetoid u
theorem mixed_box_eq_of_neg_gram_le (h : Compatible3 Z X) {s t u} (hst : s ≠ t) (hsu : s ≠ u)
    (hN : -pairing2 (X.coordinateSetoid u) (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t) ≤ (pairing4 Z X - pairing4 X X) / 2) :
    Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t = Z.coordinateSetoid s ⊞₂ X.coordinateSetoid u := by
  have hp : Orthogonal2 (X.coordinateSetoid s) (X.coordinateSetoid u) (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t) := show _ + _ = 0 by
    linarith [inner_add_nonpos_of_box_eq_zero (X.opposite_projective_midpoints hsu) (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t), gram_mixed_box_eq_pairing_sub h hst,
      inner_comm (X.coordinateSetoid u) (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t)]
  rw [← Orthogonal2.field_point_ext_of_base_change (X.opposite_projective_midpoints hsu) hp, box_projective_pair_cancel h hst]
theorem MixedBoxConstant.dualValuation (h : MixedBoxConstant Z X) : MixedBoxConstant Z.dualValuation X.dualValuation := fun s t u hst hsu => by
  obtain ⟨γ, hγ⟩ := exists_gl_dual_coordinates (K := K) (p := p)
  simpa only [hγ] using h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne hsu)
end AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
