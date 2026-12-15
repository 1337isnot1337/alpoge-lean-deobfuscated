/- Reading edition
Uses shared rounding data to construct an opposite filtration and an extension realizing
rounded weights with projective norm, cancellation, and Gram positivity guarantees.
-/

module

public import P.PrimeCoordinates.A.AffineCompatibleWeightedSystems
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantFiltrationPair ResidualDecomposition

theorem map_box_smul_of_cancels_on_steps {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} (d : EquivariantDimensionMap a b) {x x' z : M.F}
    (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x')) (hz : Filtration2.CancelsOnSteps x x' z) (t : ℝ≥0) :
    d.toFiltration3 (z ⊞₂ t • x) = d.toFiltration3 z ⊞₂ t • d.toFiltration3 x := by
  simp only [EquivariantDimensionMap.toFiltration3]
  rw [toFiltration_box_of_gram_le, toFiltration_smul]
  rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, (map_cancellation_and_gram d.toDimensionPreservingMap h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure WeightedStepFiberCompatibility (σ : AffineWeightedSystem K p) (l : ℝ≥0) (Φ : EquivariantFamilyData (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  levelCondition : IsRegularRoundingLevel p σ.B.m l
  shiftedVertexProduct : σ.S.d.toFiltration3 Φ.shiftedVertexProduct = σ.B.level2 (BoundedProfile.const l).roundingDeficit (BoundedProfile.const l).roundingExcess 0
  primeIndex : σ.S.d.toFiltration3 u = σ.B.level2 (BoundedProfile.const l).roundingExcess (BoundedProfile.const l).roundingDeficit 0
  fixed : ∀ g, σ.S.src.a.toFiltration3 (reindexHom p succEmbedding g) u = u
  admissibleMultiplicityFamilies : σ.X.cancelsAt 0 u
def oppositeCandidate {σ : AffineWeightedSystem K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace WeightedStepFiberCompatibility
variable {σ : AffineWeightedSystem K p} {l : ℝ≥0} {Φ : EquivariantFamilyData (l • σ.X) 0} {u : σ.S.src.M.F} (h : WeightedStepFiberCompatibility σ l Φ u)
include h
theorem mapped_vertex_opposite_mapped_input : Filtration2.IsOpposite (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) (σ.S.d.toFiltration3 u) := by
  rw [h.shiftedVertexProduct, h.primeIndex]
  exact σ.B.profile_difference_opposite_swap _ _ 0
theorem scaled_pair_cancels_input : (l • σ.X).cancelsAt 0 u := (isOpposite_f_h σ.X 0).compatible_smul_pair h.admissibleMultiplicityFamilies l
omit h in
theorem scaled_pair_cancels_shifted_vertex (Φ : EquivariantFamilyData (l • σ.X) 0) : (l • σ.X).cancelsAt 0 Φ.shiftedVertexProduct :=
  (isOpposite_f_h _ 0).compatible_box (EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ Φ.admissibleMultiplicityFamilies).1 ((isOpposite_f_h _ 0).compatible_smul (isOpposite_f_h _ 0).compatible_right _)
theorem opposite_candidate_fixed (g : finitaryGL p) : σ.S.src.a.toFiltration3 (reindexHom p succEmbedding g) (oppositeCandidate l u) = oppositeCandidate l u := by
  rw [oppositeCandidate, action_box, ResidualDecomposition.arithmeticAction_smul_apply, h.fixed, action_reindexSucc_h_zero]
theorem mapped_base_opposite_candidate : Filtration2.IsOpposite (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) := by
  have o : Filtration2.IsOpposite (σ.S.d.toFiltration3 ((l • σ.X).f 0)) (σ.S.d.toFiltration3 ((l • σ.X).h 0)) := (σ.has_const_smul l).exists_nonzero_common_multiplier.eval_pairing_cancels
  rw [← Φ.shifted_add_half_f0_eq_b, oppositeCandidate, map_box_smul_of_cancels_on_steps _ o (scaled_pair_cancels_shifted_vertex Φ), map_box_smul_of_cancels_on_steps _ o.symm h.scaled_pair_cancels_input.symm]
  exact (o.smul _).box h.mapped_vertex_opposite_mapped_input (o.compatible_smul_pair (map_cancellation_and_gram _ o (scaled_pair_cancels_shifted_vertex Φ)).1 _)
    (o.compatible_smul_pair (map_cancellation_and_gram _ o h.scaled_pair_cancels_input).1 _)
theorem base_opposite_candidate : Filtration2.IsOpposite Φ.b (oppositeCandidate l u) := opposite_of_toFiltration_opposite σ.S.d.toDimensionPreservingMap h.mapped_base_opposite_candidate
theorem mapped_pair_cancels_weight (δ : BoundedProfile) : Filtration2.CancelsOnSteps (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) ((σ.B.weight3 δ).f 1) := by
  have o := isOpposite_f_h (σ.B.weight3 δ) 1
  have exists_nonzero_common_multiplier := (σ.has_const_smul l).exists_nonzero_common_multiplier
  have kf : ∀ γ, (σ.B.weight3 δ).cancelsAt 1 ((σ.B.weight3 γ).f 0) := fun γ =>
    (σ.B.realizations_compatible γ δ).cancelsOnSteps_F (admissible_coordForm 1) (by simp) (e_ne_zero2 0) (.inl (by simp))
  have hWeightCondition2 : ∀ γ, (σ.B.weight3 δ).cancelsAt 1 ((σ.B.weight3 γ).h 0) := fun γ => (σ.B.realizations_compatible γ δ).cancelsAt_h_of_ne _ zero_ne_one
  refine (cancelsOnSteps_swap_opposite_pairs h.mapped_base_opposite_candidate o ?_ ?_).1
  · rw [← Φ.shifted_add_half_f0_eq_b, map_box_smul_of_cancels_on_steps _ exists_nonzero_common_multiplier.eval_pairing_cancels (scaled_pair_cancels_shifted_vertex Φ), h.shiftedVertexProduct, ← exists_nonzero_common_multiplier.1]
    exact o.compatible_box (o.compatible_box (kf _) (hWeightCondition2 _)) (o.compatible_smul (kf _) _)
  · rw [oppositeCandidate, map_box_smul_of_cancels_on_steps _ exists_nonzero_common_multiplier.eval_pairing_cancels.symm h.scaled_pair_cancels_input.symm, h.primeIndex, ← exists_nonzero_common_multiplier.2]
    exact o.compatible_box (o.compatible_box (kf _) (hWeightCondition2 _)) (o.compatible_smul (hWeightCondition2 _) _)
theorem base_pair_cancels_compatible_steps {G : EquivariantFiltrationPair σ.S.src.a} (hc : Compatible3 σ.X G) (hG : Φ.HasDefectBound G 0) (hu : G.cancelsAt 1 u) :
    Filtration2.CancelsOnSteps Φ.b (oppositeCandidate l u) (G.f 1) ∧ Filtration2.CancelsOnSteps Φ.b (oppositeCandidate l u) (G.h 1) := by
  have hc' : Compatible3 (l • σ.X) G := by simpa only [EquivariantFiltrationPair.one_smul3] using hc.smul l 1
  have o := isOpposite_f_h G 1
  exact cancelsOnSteps_swap_opposite_pairs h.base_opposite_candidate o (Φ.levels_succ_of_defect_nonpos hc' (hG 2 le_rfl) 0).1
    (o.compatible_box hu (o.compatible_smul (hc'.cancelsAt_h_of_ne G zero_ne_one) _))
theorem cancellation_and_gram_nonneg {z : σ.S.src.M.F} (hf : pairing2 z ((l • σ.X).f 0) = 0) (hh : pairing2 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ pairing2 z Φ.shiftedVertexProduct) (h₂ : 0 ≤ pairing2 z u) : Filtration2.CancelsOnSteps Φ.b (oppositeCandidate l u) z ∧ 0 ≤ pairing2 z (oppositeCandidate l u) := by
  have h₃ := inner_box_left_of_compatible z Φ.shiftedVertexProduct ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := inner_box_left_of_compatible z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.shifted_add_half_f0_eq_b, inner_smul_right2, hf, mul_zero, add_zero] at h₃
  rw [inner_smul_right2, hh, mul_zero, add_zero] at h₄
  exact ⟨h.base_opposite_candidate.cancels_of_le_either (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem map_H_zero_box_add_eq_weight_f_one {T : admissibleDefect K (finitaryGL p)} (E : Ext (σ.S.upper_companion (reindexHom p succEmbedding)) T)
    {c : EquivariantDimensionMap (σ.S.src.a.comp (reindexHom p succEmbedding)) T.src.a} (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b (E.i.toFiltration3 (oppositeCandidate l u)))
    (hd : ∀ x, pairing2 (σ.S.d.toFiltration3 x) (σ.S.d.toFiltration3 Φ.b) ≤ pairing2 x Φ.b →
      Filtration2.CancelsOnSteps (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) (σ.S.d.toFiltration3 x) → T.d.toFiltration3 (c.toFiltration3 x) = E.i'.toFiltration3 (σ.S.d.toFiltration3 x)) :
    T.d.toFiltration3 (c.toFiltration3 Φ.H₀ ⊞₂ E.i.toFiltration3 (oppositeCandidate l u)) = E.i'.toFiltration3 ((σ.B.weight3 (BoundedProfile.const l).roundedProfile).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.constant_weight_fiber_decomposition h.levelCondition Φ
  have o := h.mapped_base_opposite_candidate
  have hConstSpec := h.mapped_pair_cancels_weight (BoundedProfile.const l).roundedProfile
  have hCancels : Filtration2.CancelsOnSteps (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) (σ.S.d.toFiltration3 Φ.H₀) :=
    split ▸ o.compatible_box o.compatible_left hConstSpec
  have e₁ := hd _ prod.le hCancels
  have e₂ : T.d.toFiltration3 (E.i.toFiltration3 (oppositeCandidate l u)) = E.i'.toFiltration3 (σ.S.d.toFiltration3 (oppositeCandidate l u)) := E.comm _
  have hGramEq : pairing2 (T.d.toFiltration3 (c.toFiltration3 Φ.H₀)) (T.d.toFiltration3 (E.i.toFiltration3 (oppositeCandidate l u))) = pairing2 (c.toFiltration3 Φ.H₀) (E.i.toFiltration3 (oppositeCandidate l u)) := by
    rw [e₁, e₂, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, gram_mapFiltration, o.inner_opposite_eq_neg hCancels, prod]
    exact ((hc.of_equiv2.inner_opposite_eq_neg (hc.eval_pairing_cancels _)).trans (congrArg _ (hc.inner_eq_integral_mul _))).symm
  refine (toFiltration_box_of_gram_le T.d.toDimensionPreservingMap hGramEq.le).trans ?_
  change T.d.toFiltration3 _ ⊞₂ T.d.toFiltration3 _ = _
  rw [e₁, e₂, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, ← isoTransfer_add, split, box_comm (σ.S.d.toFiltration3 Φ.b), o.box_opposite_cancel hConstSpec]
  rfl

theorem exists_rounded_family : ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext (σ.S.upper_companion (reindexHom p succEmbedding)) T) (Q : VectorFiltrationSystem T.src.a),
    (∀ v ≠ 0, T.d.toFiltration3 (Q.F v) = E.i'.toFiltration3 ((σ.B.weight3 (BoundedProfile.const l).roundedProfile).F (embedVector succEmbedding v))) ∧
    (p ^ 2 + 1) * norm2 (Q.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => Q.F (projectiveVector s)) ^ 2 ∧
    (∀ G, Compatible3 σ.X G → Φ.HasDefectBound G 0 → G.cancelsAt 1 u → Q.HasDefectBound ((G.upper_companion succEmbedding).transfer3 E.i)) ∧
    ∀ z, pairing2 z ((l • σ.X).f 0) = 0 → pairing2 z ((l • σ.X).h 0) = 0 → 0 ≤ pairing2 z Φ.H₀ → 0 ≤ pairing2 z Φ.shiftedVertexProduct → 0 ≤ pairing2 z u →
      0 ≤ pairing2 (E.i.toFiltration3 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hTargetEq, hd⟩ :=
    exists_ext_compat_pair (σ.S.upper_companion (reindexHom p succEmbedding)) Φ.b (oppositeCandidate l u) h.mapped_base_opposite_candidate Φ.action_b_eq h.opposite_candidate_fixed
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.exists_rounded_family σ.S.src.one (σ.constant_weight_fiber_decomposition h.levelCondition Φ).1.le c hc fun g => by
    rw [← E.i.toFiltration_equivariant, GroupAction2.induced_comp, h.opposite_candidate_fixed]
  refine ⟨T, E, Q, fun v hv => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_move_weighted_copies hv
    rw [← Q.F_equivariant g _ (e_ne_zero2 0), T.d.toFiltration_equivariant, hQ, h.map_H_zero_box_add_eq_weight_f_one E hc hd, ← E.i'.toFiltration_equivariant, GroupAction2.induced_comp, action_reindexSucc_f_succ _ g 0]
  · obtain ⟨G', exists_nonzero_common_multiplier, admissibleMultiplicityFamilies⟩ := hG G hK
    obtain ⟨kf, hWeightCondition2⟩ := h.base_pair_cancels_compatible_steps hc' hK hu
    have hAgreeF : c.toFiltration3 ((G.upper_companion succEmbedding).f 0) = E.i.toFiltration3 ((G.upper_companion succEmbedding).f 0) := hTargetEq _ (by rwa [reindex_f])
    have hAgreeH : c.toFiltration3 ((G.upper_companion succEmbedding).h 0) = E.i.toFiltration3 ((G.upper_companion succEmbedding).h 0) := hTargetEq _ (by rwa [reindex_h])
    rwa [VectorFiltrationSystem.HasDefectBound, cancelsAt, cancelsAt, exists_nonzero_common_multiplier.1, exists_nonzero_common_multiplier.2, hAgreeF, hAgreeH] at admissibleMultiplicityFamilies
  · obtain ⟨hSpec, h₃⟩ := h.cancellation_and_gram_nonneg hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (inner_box_left_of_compatible _ _ _)
    · rw [← hTargetEq z hSpec]
      exact h₀.trans (gram_le_gram_toFiltration c.toDimensionPreservingMap _ _)
    · rwa [EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, gram_mapFiltration]
end WeightedStepFiberCompatibility

end AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
