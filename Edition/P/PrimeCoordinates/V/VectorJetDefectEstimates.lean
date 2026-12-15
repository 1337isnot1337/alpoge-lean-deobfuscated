/- Reading edition
Defines vector jets from projective interpolation of a pair and a vanishing-weights
condition, then bounds their quadratic defects, gram pairings and norms by multiples of
the approximation parameter η.
-/

module

public import P.PrimeCoordinates.P.PrimeFieldInterpolationProjectiveStar
public import P.PrimeCoordinates.P.ProjectiveLineCoordinateSymmetries

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace Analytic4
def vectorJet (X : EquivariantFiltrationPair a) (j : ℕ) (c : CellDecomposition M) (v : CoordSpace p) : M.F :=
  (primeFieldInterp fun s => X.F (incidentLine v s)).gradedJetSpace j (0 : K) c
structure VanishingWeights (X : EquivariantFiltrationPair a) (j : ℕ) (c : CellDecomposition M) (η : ℝ) : Prop where
  inv : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) c.z = c.z ∧ a.toFiltration3 (reindexHom p succEmbedding g) c.z' = c.z'
  eval_pairing_cancels : ∀ x, X.cancelsAt 0 x → Filtration2.CancelsOnSteps c.z c.z' x
  controlled_approx_of_same_point : dist (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  hApproxBound2 : dist (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem chosen_weights_congr {n n' m m' : M.F} (h : Filtration2.IsOpposite n n') (h' : Filtration2.IsOpposite m m') (e : n = m)
    (e' : n' = m') (j θ ϱ) : primePowerCell p h j θ ϱ = primePowerCell p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem chosen_weights_vanishing (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ϱ : ℕ) : VanishingWeights X j (primePowerCell p X.of_equiv2 j θ ϱ) (dist (X.f 0) ((X.f 0).truncate2 ϱ) + 2 / p ^ j) := by
  have hQ : (FrobeniusData.iterateFrobenius2 K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  have hd := rescaled_rounded_pair_dist_le (p := p) X.of_equiv2 j θ ϱ hM hθ
  refine ⟨fun g => ?_, fun x => rounded_pair_cancels_on_steps X.of_equiv2 j θ ϱ, hQ ▸ hd.1, hQ ▸ hd.2⟩
  have h' := (isoTransfer_equiv (a.hom (reindexHom p succEmbedding g)) (a.size2 _ Unit)).2 X.of_equiv2
  have hc := map_rounded_pair_of_opposite (p := p) X.of_equiv2 j θ ϱ _ _ h'
  rw [chosen_weights_congr h' X.of_equiv2 (shift_action_f_zero X g) (shift_action_h_zero X g)] at hc
  exact ⟨hc.1.symm, hc.2.symm⟩
variable (X : EquivariantFiltrationPair a) (j : ℕ) (c : CellDecomposition M)
theorem vectorJet_basis_zero : vectorJet X j c (e p 0) = (primeFieldInterp fun s => X.F (projectiveVector s)).gradedJetSpace j (0 : K) c := by
  rw [vectorJet, incident_line_basis_zero]
theorem norm_at_infty_eq_family_norm : norm2 X.vectorStarAtInfinity = projectiveStarNorm fun s => X.F (projectiveVector s) := rfl
theorem vectorJet_smul {r : ZMod p} (hr : r ≠ 0) (v : CoordSpace p) : vectorJet X j c (r • v) = vectorJet X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_projective_scaling hr
  rw [vectorJet, vectorJet, funext (incident_line_smul_reparam X hr h₁ h₂ v), ← projective_embedding_zero (K := K) (p := p),
    graded_jet_space_change_coordinates (fun s => X.F (incidentLine v s)), h₂, mul_zero]
theorem vectorJet_basis_zero_law : (vectorJet X j c (e p 0)).extendedGroupLaw = X.vectorStarAtInfinity.extendedGroupLaw := by
  rw [vectorJet_basis_zero, graded_jet_space_law_eq_fiber_law]; rfl
theorem vectorJet_basis_zero_norm : norm2 (vectorJet X j c (e p 0)) = norm2 X.vectorStarAtInfinity := by
  rw [vectorJet_basis_zero, norm_graded_jet_space_eq_fiber_norm]; rfl
theorem vectorJet_basis_zero_firstMoment : (vectorJet X j c (e p 0)).mean2 = 0 := by
  have hs : X.vectorStarAtInfinity.mean2 = 0 := by
    change (projectiveStar (fun s => X.F (projectiveVector s)) OnePoint.infty).mean2 = 0
    rw [first_moment_fiber_eq_sum]
    exact Finset.sum_eq_zero fun s _ => X.degree_norm_embed (projective_vector_ne_zero s)
  rw [← hs]; simp only [Filtration2.mean2, vectorJet_basis_zero_law]
theorem vectorJet_dist_truncate (A : ℝ≥0) : dist (vectorJet X j c (e p 0)) ((vectorJet X j c (e p 0)).truncate2 A) =
    dist X.vectorStarAtInfinity (X.vectorStarAtInfinity.truncate2 A) := by
  have h₁ := Filtration2.dist_truncate_sq A (vectorJet X j c (e p 0))
  have h₂ := Filtration2.dist_truncate_sq A X.vectorStarAtInfinity
  rw [vectorJet_basis_zero_law] at h₁
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (h₁.trans h₂.symm)
theorem chosen_weights_map (θ : ℝ) (ϱ : ℕ) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) {n n' : N.F}
    (hn : Filtration2.IsOpposite n n')
    (hk : ∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ hφ x)) : ∑ s, pairing2 (FiniteRankModel.mapFiltration φ hφ (X.F (projectiveVector s))) n ≤
      pairing2 (FiniteRankModel.mapFiltration φ hφ (vectorJet X j (primePowerCell p X.of_equiv2 j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := pushforward_map_compatibility (primePowerCell p X.of_equiv2 j θ ϱ) φ hφ
  have hc := (cancelsOnSteps_swap_opposite_pairs c'.of_equiv2 hn (hz ▸ hk _) (hz' ▸ hk _)).1
  rw [vectorJet_basis_zero, graded_jet_space_map _ j _ _ φ hφ c' hz hz']
  exact sum_gram_le_gram_jet _ j _ hc
namespace VanishingWeights
variable {X j c} {η : ℝ} (h : VanishingWeights X j c η)
include h
theorem vectorJet_equivariant (g : finitaryGL p) {v : CoordSpace p} (hWitness : v ≠ 0) :
    a.toFiltration3 (reindexHom p succEmbedding g) (vectorJet X j c v) = vectorJet X j c (g.1 v) := by
  rw [vectorJet, vectorJet, GroupAction2.toFiltration3, graded_jet_space_map _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← shift_action_incident_line]
  exact X.F_equivariant2 _ _ (incident_line_ne_zero hWitness s)
theorem scaled_adjoint_product_nonneg {Z : M.F} (hDataZ : X.cancelsAt 0 Z) :
    ∑ s, pairing2 (X.F (projectiveVector s)) Z ≤ pairing2 (vectorJet X j c (e p 0)) Z := by
  rw [vectorJet_basis_zero]; exact sum_gram_le_gram_jet _ j _ (h.eval_pairing_cancels Z hDataZ)
theorem vectorJet_gram_V_and_orthogonal : pairing2 (vectorJet X j c (e p 0)) X.V = (p + 1) * norm2 (X.f 0) ^ 2 ∧
    Orthogonal2 X.V X.V' (vectorJet X j c (e p 0)) := by
  have hk := jet_gram_eq_sum_and_orthogonal (z := fun s => X.F (projectiveVector s)) j (0 : K) X.opposite_V
    (cancels_on_steps_standard_line X) (h.eval_pairing_cancels _ (compatible_zero_vector_sum X)) (h.eval_pairing_cancels _ (compatible_zero_dual_sum X))
  rw [vectorJet_basis_zero]
  exact ⟨by rw [hk.1, Finset.sum_congr rfl fun s _ => gram_standard_line_vector_sum X s, sum_const_prime_projective_line], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem cancellation_defect_le {y : M.F} (hy : Filtration2.CancelsOnSteps c.z c.z' y) :
    sectionMassDefect (X.f 0) (X.h 0) y ≤ 2 * η * norm2 y := by
  set q := ((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹
  have hq : pairing2 y (q • c.z) + pairing2 y (q • c.z') = 0 := by
    rw [inner_smul_right2, inner_smul_right2, ← mul_add, (c.of_equiv2.compatible_iff_inner_add_eq_zero y).1 hy, mul_zero]
  have d₁ := (le_abs_self _).trans ((abs_inner_sub_le_norm_mul_dist y (q • c.z) (X.f 0)).trans
    (mul_le_mul_of_nonneg_left h.controlled_approx_of_same_point (normOf_nonneg y)))
  have d₂ := (le_abs_self _).trans ((abs_inner_sub_le_norm_mul_dist y (q • c.z') (X.h 0)).trans
    (mul_le_mul_of_nonneg_left h.hApproxBound2 (normOf_nonneg y)))
  change -(pairing2 y (X.f 0) + pairing2 y (X.h 0)) ≤ 2 * η * norm2 y
  linarith
theorem vectorJet_defect_zero_le : sectionMassDefect (X.f 0) (X.h 0) (vectorJet X j c (e p 0)) ≤ 2 * η * norm2 X.vectorStarAtInfinity := by
  rw [← vectorJet_basis_zero_norm X j c]
  exact h.cancellation_defect_le (by rw [vectorJet_basis_zero]; exact ProjectiveFiltration.gradedJetSpace_cancels (primeFieldInterp fun s => X.F (projectiveVector s)) j _ c)
theorem vectorJet_gram_f_one : pairing2 (vectorJet X j c (e p 0)) (X.f 1) =
    pairing2 (vectorJet X j c (e p 0)) (X.h 0) + (p + 1) * norm2 (X.f 0) ^ 2 := by
  rw [f_one_eq_h_zero_box_vector_sum X, Orthogonal2.inner_box_left_of_compatible X.opposite_V (orthogonal_sum_pair_h_zero X) h.vectorJet_gram_V_and_orthogonal.2, h.vectorJet_gram_V_and_orthogonal.1]
theorem vectorJet_defect_one_eq_zero_index : sectionMassDefect (X.f 1) (X.h 1) (vectorJet X j c (e p 0)) =
    sectionMassDefect (X.f 0) (X.h 0) (vectorJet X j c (e p 0)) := by
  have hV := h.vectorJet_gram_V_and_orthogonal.2
  change -(_ + _) = -(_ + _)
  rw [f_one_eq_h_zero_box_vector_sum X, h_one_eq_f_zero_box_dual_sum X, Orthogonal2.inner_box_left_of_compatible X.opposite_V (orthogonal_sum_pair_h_zero X) hV,
    Orthogonal2.inner_box_left_of_compatible ((box_comm _ _).trans X.opposite_V) (orthogonal_sum_pair_f_zero X).symm hV.symm]
  unfold Orthogonal2 at hV
  linarith
theorem vectorJet_defect_two_nonpos : sectionMassDefect (X.f 2) (X.h 2) (vectorJet X j c (e p 0)) ≤ 0 := by
  have hn : Filtration2.IsOpposite (X.f 2) (X.h 2) := X.filtration_compatible (admissible_coordForm 2) (by simp)
  have hk := jet_gram_eq_sum_and_orthogonal (z := fun s => X.F (projectiveVector s)) j (0 : K) hn
    (fun s => (hn.compatible_iff_inner_add_eq_zero _).2 (by rw [gram_standard_line_f_two_eq_zero, gram_standard_line_h_two_eq_zero, add_zero]))
    (h.eval_pairing_cancels _ (compatible_zero_f X 2)) (h.eval_pairing_cancels _ (compatible_zero_h X 2))
  rw [vectorJet_basis_zero]; change -(_ + _) ≤ 0; rw [hk.2.2, neg_zero]
omit [Infinite K] [Algebra (ZMod p) K] in
theorem nonneg2 : 0 ≤ η := dist_nonneg.trans h.controlled_approx_of_same_point
theorem admissibleMultiplicityFamilies (i : ℕ) (hi : i ≤ 2) :
    sectionMassDefect (X.f i) (X.h i) (vectorJet X j c (e p 0)) ≤ 2 * η * norm2 X.vectorStarAtInfinity := by
  interval_cases i
  · exact h.vectorJet_defect_zero_le
  · exact h.vectorJet_defect_one_eq_zero_index.le.trans h.vectorJet_defect_zero_le
  · exact h.vectorJet_defect_two_nonpos.trans (mul_nonneg (mul_nonneg zero_le_two h.nonneg2) (normOf_nonneg _))
theorem vectorJet_gram_sum_error_le :
    |pairing2 (vectorJet X j c (e p 0)) (X.f 0) + pairing2 (vectorJet X j c (e p 0)) (X.f 1) -
      (p + 1) * norm2 (X.f 0) ^ 2| ≤ 2 * η * norm2 X.vectorStarAtInfinity := by
  have d₀ := h.vectorJet_defect_zero_le
  unfold sectionMassDefect at d₀
  have hle := X.of_equiv2.inner_add_inner_nonpos (vectorJet X j c (e p 0))
  rw [h.vectorJet_gram_f_one, abs_le]; constructor <;> linarith
end VanishingWeights
theorem localPairing_eq_at_zero (Y : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) :
    ProjectiveFiltration.localPairing (embed2 p s) (Y.F (projectiveVector s)) (primeFieldInterp fun s => X.F (projectiveVector s)) =
      ProjectiveFiltration.localPairing (0 : K) (Y.f 0) (primeFieldInterp fun s => X.F (projectiveVector s)) := by
  classical
  obtain ⟨g, γ, hγ, hFiberEstimate4⟩ := exists_move_weighted_copies (a := a) s
  have hY := hFiberEstimate4 Y ((0 : ZMod p) : OnePoint (ZMod p))
  rw [standard_line_zero, hγ] at hY
  have hMapHomEq : (primeFieldInterp fun t => X.F (projectiveVector t)).hom (a.hom g) (a.size2 g Unit) =
      (primeFieldInterp fun t => X.F (projectiveVector t)).changeCoordinates (γ.map (algebraMap (ZMod p) K)) := by
    rw [← projective_sum_map, ← projective_sum_change_coordinates]
    exact congrArg primeFieldInterp (funext fun t => hFiberEstimate4 X t)
  rw [← hY, GroupAction2.toFiltration3, ← hγ, smul_compatibility, ← (ProjectiveFiltration.change_coordinates_pairing_formulas _
    (primeFieldInterp fun t => X.F (projectiveVector t)) _ _ _).2.2, ← hMapHomEq, ProjectiveFiltration.local_pairing_hom, projective_embedding_zero]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_projective_values_eq_norm {Y : EquivariantFiltrationPair a} (hY : X.cancelsAt 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (projectiveVector s)) (Y.F (projectiveVector s)) = norm2 (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, γ, hγ, hFiberEstimate4⟩ := exists_move_weighted_copies (a := a) s
  rw [← hγ, ← hFiberEstimate4, ← hFiberEstimate4, standard_line_zero, GroupAction2.toFiltration3, GroupAction2.toFiltration3, (isometry_mapFiltration _ _).dist_eq]
  have e := Orthogonal2.dist_box_eq_of_compatible ((box_comm _ _).trans X.of_equiv2) (Orthogonal2.symm ((X.of_equiv2.compatible_iff_inner_add_eq_zero _).1 hY))
    (compatible_self_of_box_eq_zero X.of_equiv2).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.of_equiv2] at e
  rw [dist_comm, ← e]; rfl
variable {X j c} in
theorem VanishingWeights.coord3 {η : ℝ} (h : VanishingWeights X j c η) {Y : EquivariantFiltrationPair a} (hY : X.cancelsAt 0 (Y.f 0)) :
    Y.doubleLowerThreshold ≤ X.doubleLowerThreshold + 2 * (p + 1) * pairing2 (vectorJet X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * norm2 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * norm2 X.vectorStarAtInfinity := by
  have env := ((projective_sum_realizes_score fun s => X.F (projectiveVector s)).norm_sq_variation_bounds (projective_sum_realizes_score fun s => Y.F (projectiveVector s))).2
  simp only [ProjectiveFiltration.filtrationScore, sum_prime_projective_image, extend_apply_projective_embedding, localPairing_eq_at_zero, dist_projective_values_eq_norm X hY, sum_const_prime_projective_line, norm_projective_sum,
    ← norm_at_infty_eq_family_norm] at env
  have g₁ := ProjectiveFiltration.localPairing_sub_le_inner_gradedJet (ξ := primeFieldInterp fun s => X.F (projectiveVector s)) (j := j)
    (s := (0 : K)) (c := c) (Y.f 0)
  rw [pushforward_eq_of_cancels_on_steps c (h.eval_pairing_cancels _ hY), ← vectorJet_basis_zero, inner_comm] at g₁
  have g₂ := (ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (primeFieldInterp fun s => X.F (projectiveVector s)) (0 : K)
    (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) (X.f 0)).trans (mul_le_mul_of_nonneg_right h.controlled_approx_of_same_point (normOf_nonneg _))
  rw [norm_projective_sum, ← norm_at_infty_eq_family_norm] at g₂
  have g₃ := (le_abs_self _).trans ((abs_inner_sub_le_norm_mul_dist (vectorJet X j c (e p 0))
    (Y.f 0 ⊞₂ ((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z') (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((dist_box_eq_of_compatible _ _ _ _).trans (by simpa using h.hApproxBound2))
      (normOf_nonneg _)))
  rw [vectorJet_basis_zero_norm] at g₃
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  change norm2 Y.vectorStarAtInfinity ^ 2 ≤ norm2 X.vectorStarAtInfinity ^ 2 + _ + _ + _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add g₁ g₂) g₃) hp]
end Analytic4
end AuxiliaryTheory.PrimeCoordinates
