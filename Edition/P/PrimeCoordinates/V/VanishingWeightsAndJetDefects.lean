/- Reading edition
Defines vectorJet and InvariantJetApproximation, built from primePowerCell when
M.mass2 = 1 and θ ∈ [0, 1). Bounds sectionMassDefect for i ≤ 2 by 2 η norm2
X.vectorStarAtInfinity and bounds Y.vectorStarNormSq when X.cancelsAt 0 (Y.f 0).
-/

module

public import P.PrimeCoordinates.P.PrimeFieldProjectiveFiltrationsAndJets
public import P.PrimeCoordinates.P.ProjectiveLineActionsAndGramIdentities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace VectorJetEstimates

def vectorJet (X : EquivariantFiltrationPair a) (j : ℕ) (c : CellDecomposition M) (v : CoordSpace p) : M.F :=
  (primeFieldInterp fun s => X.F (incidentLine v s)).gradedJetSpace j (0 : K) c
structure InvariantJetApproximation (X : EquivariantFiltrationPair a) (j : ℕ) (c : CellDecomposition M) (η : ℝ) : Prop where
  inv : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) c.z = c.z ∧ a.toFiltration3 (reindexHom p succEmbedding g) c.z' = c.z'
  cancelsOnSteps : ∀ x, X.cancelsAt 0 x → Filtration2.CancelsOnSteps c.z c.z' x
  approx_f_zero : dist (((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  approx_h_zero : dist (((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem primePowerCell_congr {n n' m m' : M.F} (h : Filtration2.IsOpposite n n') (h' : Filtration2.IsOpposite m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    primePowerCell p h j θ ϱ = primePowerCell p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem invariantJetApproximation_primePowerCell (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    InvariantJetApproximation X j (primePowerCell p X.isOpposite_base j θ ϱ) (dist (X.f 0) ((X.f 0).truncate2 ϱ) + 2 / p ^ j) := by
  have Q : (FrobeniusData.ofCharP K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => rounded_pair_cancels_on_steps X.isOpposite_base j θ ϱ, ?_, ?_⟩
  · have of_equiv2 := (mapFiltration_isOpposite_iff (a.hom (reindexHom p succEmbedding g)) (a.size2 _ Unit)).2 X.isOpposite_base
    have h := map_rounded_pair_of_opposite (p := p) X.isOpposite_base j θ ϱ _ _ of_equiv2
    rw [primePowerCell_congr (p := p) of_equiv2 X.isOpposite_base (shift_action_f_zero X g) (shift_action_h_zero X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (rescaled_rounded_pair_dist_le X.isOpposite_base j θ ϱ hM hθ).1
  · rw [Q]; exact (rescaled_rounded_pair_dist_le X.isOpposite_base j θ ϱ hM hθ).2

variable (X : EquivariantFiltrationPair a) (j : ℕ) (c : CellDecomposition M)
theorem vectorJet_basis_zero : vectorJet X j c (e p 0) = (primeFieldInterp fun s => X.F (projectiveVector s)).gradedJetSpace j (0 : K) c := by rw [vectorJet, incident_line_basis_zero]
theorem norm_at_infty_eq_family_norm : norm2 X.vectorStarAtInfinity = projectiveStarNorm fun s => X.F (projectiveVector s) := rfl
theorem vectorJet_smul {r : ZMod p} (hr : r ≠ 0) (v : CoordSpace p) : vectorJet X j c (r • v) = vectorJet X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_projective_scaling hr
  simp only [vectorJet, incident_line_smul_reparam X hr h₁ h₂]
  rw [← projective_embedding_zero (p := p), graded_jet_space_change_coordinates (fun s => X.F (incidentLine v s)), h₂, mul_zero]
theorem vectorJet_basis_zero_law : (vectorJet X j c (e p 0)).marginalMeasure = X.vectorStarAtInfinity.marginalMeasure := by rw [vectorJet_basis_zero, graded_jet_space_law_eq_fiber_law, vectorStarAtInfinity]
theorem vectorJet_basis_zero_norm : norm2 (vectorJet X j c (e p 0)) = norm2 X.vectorStarAtInfinity := by rw [vectorJet_basis_zero, norm_graded_jet_space_eq_fiber_norm, norm_at_infty_eq_family_norm]
theorem vectorJet_basis_zero_firstMoment : (vectorJet X j c (e p 0)).firstMoment = 0 := by
  rw [Filtration2.firstMoment, vectorJet_basis_zero_law, ← Filtration2.firstMoment, vectorStarAtInfinity, first_moment_fiber_eq_sum]
  exact Finset.sum_eq_zero fun s _ => X.firstMoment_F_eq_zero (projectiveVector_ne_zero s)
theorem vectorJet_dist_truncate (A : ℝ≥0) : dist (vectorJet X j c (e p 0)) ((vectorJet X j c (e p 0)).truncate2 A) =
    dist X.vectorStarAtInfinity (X.vectorStarAtInfinity.truncate2 A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Filtration2.dist_truncate_sq, Filtration2.dist_truncate_sq, vectorJet_basis_zero_law]
theorem sum_map_pairing_le_vectorJet (θ : ℝ) (ϱ : ℕ) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) {n n' : N.F} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ hφ x)) : ∑ s, pairing2 (FiniteRankModel.mapFiltration φ hφ (X.F (projectiveVector s))) n ≤
      pairing2 (FiniteRankModel.mapFiltration φ hφ (vectorJet X j (primePowerCell p X.isOpposite_base j θ ϱ) (e p 0))) n := by
  have of_equiv2 := (mapFiltration_isOpposite_iff φ hφ).2 X.isOpposite_base
  obtain ⟨hz, hz'⟩ := map_rounded_pair_of_opposite (p := p) X.isOpposite_base j θ ϱ φ hφ of_equiv2
  rw [vectorJet_basis_zero, graded_jet_space_map _ _ _ _ φ hφ _ hz hz']
  exact sum_gram_le_gram_jet _ _ _ (rounded_pair_cancels_on_steps of_equiv2 j θ ϱ (cancelsOnSteps_swap_opposite_pairs of_equiv2 hn (hk _) (hk _)).1)

namespace InvariantJetApproximation
variable {X j c} {η : ℝ} (h : InvariantJetApproximation X j c η)
include h
theorem vectorJet_equivariant (g : finitaryGL p) {v : CoordSpace p} (hWitness : v ≠ 0) :
    a.toFiltration3 (reindexHom p succEmbedding g) (vectorJet X j c v) = vectorJet X j c (g.1 v) := by
  rw [vectorJet, GroupAction2.toFiltration3, graded_jet_space_map _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, vectorJet]
  congr 2
  funext s
  exact (X.F_equivariant _ _ (incident_line_ne_zero hWitness s)).trans (congrArg X.F (shift_action_incident_line g v s))
theorem sum_pairing_le_vectorJet {Z : M.F} (hDataZ : X.cancelsAt 0 Z) : ∑ s, pairing2 (X.F (projectiveVector s)) Z ≤ pairing2 (vectorJet X j c (e p 0)) Z := by
  rw [vectorJet_basis_zero]; exact sum_gram_le_gram_jet _ _ _ (h.cancelsOnSteps Z hDataZ)
theorem vectorJet_gram_V_and_orthogonal : pairing2 (vectorJet X j c (e p 0)) X.V = (p + 1) * norm2 (X.f 0) ^ 2 ∧ PairingSumZero X.V X.V' (vectorJet X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := jet_gram_eq_sum_and_orthogonal j (0 : K) X.opposite_V (cancels_on_steps_standard_line X) (h.cancelsOnSteps _ (compatible_zero_vector_sum X))
    (h.cancelsOnSteps _ (compatible_zero_dual_sum X))
  rw [← vectorJet_basis_zero] at eq par
  simp only [gram_standard_line_vector_sum, sum_const_prime_projective_line] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem cancellation_defect_le {y : M.F} (hy : Filtration2.CancelsOnSteps c.z c.z' y) : sectionMassDefect (X.f 0) (X.h 0) y ≤ 2 * η * norm2 y := by
  set δ := ((FrobeniusData.ofCharP K p).Q j)⁻¹
  have par : PairingSumZero (δ • c.z) (δ • c.z') y := PairingSumZero.smul_left2 ((c.isOpposite.compatible_iff_inner_add_eq_zero y).1 hy) δ
  have h₁ := (inner_sub_le_norm_mul_dist y _ _).trans (mul_le_mul_of_nonneg_left h.approx_f_zero (normOf_nonneg y))
  have h₂ := (inner_sub_le_norm_mul_dist y _ _).trans (mul_le_mul_of_nonneg_left h.approx_h_zero (normOf_nonneg y))
  rw [PairingSumZero] at par
  rw [sectionMassDefect]; linarith
theorem vectorJet_defect_zero_le : sectionMassDefect (X.f 0) (X.h 0) (vectorJet X j c (e p 0)) ≤ 2 * η * norm2 X.vectorStarAtInfinity := by
  rw [← vectorJet_basis_zero_norm X j c]; exact h.cancellation_defect_le (ProjectiveFiltration.gradedJetSpace_cancels _ _ _ _)
theorem vectorJet_gram_f_one : pairing2 (vectorJet X j c (e p 0)) (X.f 1) =
    pairing2 (vectorJet X j c (e p 0)) (X.h 0) + (p + 1) * norm2 (X.f 0) ^ 2 := by
  rw [f_one_eq_h_zero_box_vector_sum, PairingSumZero.inner_box_right_of_pairingSumZero X.opposite_V (orthogonal_sum_pair_h_zero X) h.vectorJet_gram_V_and_orthogonal.2, h.vectorJet_gram_V_and_orthogonal.1]
theorem vectorJet_defect_one_eq_zero_index :
    sectionMassDefect (X.f 1) (X.h 1) (vectorJet X j c (e p 0)) = sectionMassDefect (X.f 0) (X.h 0) (vectorJet X j c (e p 0)) := by
  have par := h.vectorJet_gram_V_and_orthogonal.2
  rw [sectionMassDefect, sectionMassDefect, h.vectorJet_gram_f_one, h_one_eq_f_zero_box_dual_sum,
    PairingSumZero.inner_box_right_of_pairingSumZero ((box_comm _ _).trans X.opposite_V) (orthogonal_sum_pair_f_zero X).symm par.symm, ← h.vectorJet_gram_V_and_orthogonal.1]
  rw [PairingSumZero] at par
  linarith
theorem vectorJet_defect_two_nonpos : sectionMassDefect (X.f 2) (X.h 2) (vectorJet X j c (e p 0)) ≤ 0 := by
  have h₁ := h.sum_pairing_le_vectorJet (compatible_zero_f X 2)
  have h₂ := h.sum_pairing_le_vectorJet (compatible_zero_h X 2)
  simp only [gram_standard_line_f_two_eq_zero, gram_standard_line_h_two_eq_zero, Finset.sum_const_zero] at h₁ h₂
  rw [sectionMassDefect]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem nonneg2 : 0 ≤ η := dist_nonneg.trans h.approx_f_zero
theorem sectionMassDefect_le (i : ℕ) (hi : i ≤ 2) : sectionMassDefect (X.f i) (X.h i) (vectorJet X j c (e p 0)) ≤ 2 * η * norm2 X.vectorStarAtInfinity := by
  have := h.nonneg2
  have := normOf_nonneg X.vectorStarAtInfinity
  interval_cases i
  · exact h.vectorJet_defect_zero_le
  · exact h.vectorJet_defect_one_eq_zero_index.trans_le h.vectorJet_defect_zero_le
  · exact h.vectorJet_defect_two_nonpos.trans (by positivity)
theorem vectorJet_gram_sum_error_le : |pairing2 (vectorJet X j c (e p 0)) (X.f 0) + pairing2 (vectorJet X j c (e p 0)) (X.f 1) - (p + 1) * norm2 (X.f 0) ^ 2| ≤
    2 * η * norm2 X.vectorStarAtInfinity := by
  have h₁ := h.vectorJet_defect_zero_le
  have h₂ := X.isOpposite_base.inner_add_inner_nonpos (vectorJet X j c (e p 0))
  rw [sectionMassDefect] at h₁
  rw [h.vectorJet_gram_f_one, abs_le]
  constructor <;> linarith
end InvariantJetApproximation

theorem localPairing_eq_at_zero (Y : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) :
    ProjectiveFiltration.localPairing (embed2 p s) (Y.F (projectiveVector s)) (primeFieldInterp fun s => X.F (projectiveVector s)) =
      ProjectiveFiltration.localPairing (0 : K) (Y.f 0) (primeFieldInterp fun s => X.F (projectiveVector s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := exists_reparam_standard_line_from_zero (a := a) s
  have hHomEval : (primeFieldInterp fun s => X.F (projectiveVector s)).hom (a.hom g) (a.size2 g Unit) =
      (primeFieldInterp fun s => X.F (projectiveVector s)).changeCoordinates (γ.map (algebraMap (ZMod p) K)) := by
    rw [← projective_sum_map, ← projective_sum_change_coordinates]
    exact congrArg primeFieldInterp (funext (hg X))
  have label : FiniteRankModel.mapFiltration (a.hom g) (a.size2 g Unit) (Y.f 0) = Y.F (projectiveVector s) := by
    rw [← h₀, ← hg Y, standard_line_zero, GroupAction2.toFiltration3]
  rw [← ProjectiveFiltration.local_pairing_hom _ (0 : K) (Y.f 0) (a.hom g) (a.size2 g Unit), hHomEval, label, (ProjectiveFiltration.change_coordinates_pairing_formulas _ 0 _ _ _).2.2,
    ← projective_embedding_zero (p := p), ← projective_embedding_smul, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_projective_values_eq_norm {Y : EquivariantFiltrationPair a} (hY : X.cancelsAt 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (projectiveVector s)) (Y.F (projectiveVector s)) = norm2 (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := exists_map_basis_zero_standard_line s
  have of_equiv2 : X.h 0 ⊞₂ X.f 0 = 0 := (box_comm _ _).trans X.isOpposite_base
  rw [← hg, ← X.F_equivariant g _ (e_ne_zero2 0), ← Y.F_equivariant g _ (e_ne_zero2 0), GroupAction2.toFiltration3, GroupAction2.toFiltration3, (isometry_mapFiltration _ _).dist_eq,
    ← PairingSumZero.dist_box_right_eq_of_orthogonal of_equiv2 (orthogonal_zero_pair_f X 0).symm (PairingSumZero.symm ((X.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.isOpposite_base, norm2]
variable {X j c} in
theorem InvariantJetApproximation.vectorStarNormSq_le_of_cancelsAt_zero {η : ℝ} (h : InvariantJetApproximation X j c η) {Y : EquivariantFiltrationPair a} (hY : X.cancelsAt 0 (Y.f 0)) :
    Y.vectorStarNormSq ≤ X.vectorStarNormSq + 2 * (p + 1) * pairing2 (vectorJet X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * norm2 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * norm2 X.vectorStarAtInfinity := by
  set ξ : FrobeniusProjectiveFiltration p M := primeFieldInterp fun s => X.F (projectiveVector s)
  set δ := ((FrobeniusData.ofCharP K p).Q j)⁻¹
  have env := ((projective_sum_realizes_score fun s => X.F (projectiveVector s)).norm_sq_variation_bounds (projective_sum_realizes_score fun s => Y.F (projectiveVector s))).2
  simp only [filtration_score_eq_sum_sub_degree, sum_prime_projective_image, extend_apply_projective_embedding, localPairing_eq_at_zero, dist_projective_values_eq_norm X hY, sum_const_prime_projective_line, norm_projective_sum] at env
  have S := normOf_nonneg X.vectorStarAtInfinity
  have h7 := ξ.localPairing_sub_le_inner_gradedJet j (0 : K) c (Y.f 0)
  rw [pushforward_eq_of_cancels_on_steps c (h.cancelsOnSteps _ hY), ← vectorJet_basis_zero, inner_comm] at h7
  have hXiShift := ξ.local_pairing_sub_le_dist_mul_norm (0 : K) (δ • c.z) (X.f 0)
  rw [norm_projective_sum, ← norm_at_infty_eq_family_norm] at hXiShift
  have hTranslatedDist := inner_sub_le_norm_mul_dist (vectorJet X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := dist_box_le_add_dist (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [vectorJet_basis_zero_norm] at hTranslatedDist
  have con : ProjectiveFiltration.localPairing (0 : K) (Y.f 0) ξ - ProjectiveFiltration.localPairing (0 : K) (X.f 0) ξ ≤
      pairing2 (vectorJet X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * norm2 X.vectorStarAtInfinity := by
    nlinarith [mul_le_mul_of_nonneg_right h.approx_f_zero S, mul_le_mul_of_nonneg_left (box.trans h.approx_h_zero) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [vectorStarNormSq, vectorStarNormSq, norm_at_infty_eq_family_norm Y, norm_at_infty_eq_family_norm X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end VectorJetEstimates
end AuxiliaryTheory.PrimeCoordinates
