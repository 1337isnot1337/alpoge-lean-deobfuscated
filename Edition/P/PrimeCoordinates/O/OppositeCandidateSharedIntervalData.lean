/- Reading edition
Packages the shared interval data for an affine weighted system and defines an opposite
candidate by shifting along a scaled direction. It proves that the candidate stays
opposite, fixed, and cancelling, and then builds an extension realizing it.
-/

module
public import P.PrimeCoordinates.A.AffineWeightedSystemTransport
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PushLemmas
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantFiltrationPair WeightedCopies

theorem map_box_smul_of_cancels_on_steps {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} (d : EquivariantDimensionMap a b)
    {x x' z : M.F} (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x')) (hz : Filtration2.CancelsOnSteps x x' z) (t : ℝ≥0) :
    d.toFiltration3 (z ⊞₂ t • x) = d.toFiltration3 z ⊞₂ t • d.toFiltration3 x := by
  have hk := map_cancellation_and_gram d.toDimensionPreservingMap h hz
  have hle : pairing2 (d.toFiltration3 z) (d.toFiltration3 (t • x)) ≤ pairing2 z (t • x) := by
    rw [EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, toFiltration_smul, inner_smul_right2, inner_smul_right2, hk.2.1]
  rw [EquivariantDimensionMap.toFiltration3, toFiltration_box_of_gram_le d.toDimensionPreservingMap hle, toFiltration_smul]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure WeightedStepFiberCompatibility (σ : AffineWeightedSystem K p) (l : ℝ≥0) (Φ : EquivariantFamilyData (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  level_mem : IsRegularRoundingLevel p σ.B.m l
  shiftedVertexProduct : σ.S.d.toFiltration3 Φ.shiftedVertexProduct = σ.B.level2 (GaloisWeightFamily.const l).roundingDeficit (GaloisWeightFamily.const l).extendedProfile3 0
  comm_eq : σ.S.d.toFiltration3 u = σ.B.level2 (GaloisWeightFamily.const l).extendedProfile3 (GaloisWeightFamily.const l).roundingDeficit 0
  fixed : ∀ g, σ.S.src.a.toFiltration3 (reindexHom p succEmbedding g) u = u
  admissibleMultiplicityFamilies : σ.X.cancelsAt 0 u
def oppositeCandidate {σ : AffineWeightedSystem K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace WeightedStepFiberCompatibility
variable {σ : AffineWeightedSystem K p} {l : ℝ≥0} {Φ : EquivariantFamilyData (l • σ.X) 0} {u : σ.S.src.M.F} (h : WeightedStepFiberCompatibility σ l Φ u)
include h
theorem mapped_vertex_opposite_mapped_input : Filtration2.IsOpposite (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) (σ.S.d.toFiltration3 u) := by
  rw [h.shiftedVertexProduct, h.comm_eq]
  exact σ.B.profile_difference_opposite_swap _ _ 0

theorem scaled_pair_cancels_input : (l • σ.X).cancelsAt 0 u :=
  (isOpposite_f_h σ.X 0).compatible_smul_pair h.admissibleMultiplicityFamilies l

omit h in
theorem scaled_pair_cancels_shifted_vertex (Φ : EquivariantFamilyData (l • σ.X) 0) : (l • σ.X).cancelsAt 0 Φ.shiftedVertexProduct := by
  have ho := isOpposite_f_h (l • σ.X) 0
  exact ho.compatible_box (EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ Φ.admissibleMultiplicityFamilies).1 (ho.compatible_smul ho.compatible_right _)

omit h in
private theorem scaled_cancelsAt_map {z : σ.S.src.M.F} (hz : (l • σ.X).cancelsAt 0 z) :
    (l • σ.X').cancelsAt 0 (σ.S.d.toFiltration3 z) := by
  have hc := σ.isActiveSlot.smul l
  show Filtration2.CancelsOnSteps ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.toFiltration3 z)
  rw [hc.1, hc.2]
  exact (map_cancellation_and_gram σ.S.d.toDimensionPreservingMap hc.eval_pairing_cancels hz).1

private theorem map_shift_formulas :
    σ.S.d.toFiltration3 Φ.b = σ.S.d.toFiltration3 Φ.shiftedVertexProduct ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.toFiltration3 (oppositeCandidate l u) = σ.S.d.toFiltration3 u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.isActiveSlot.smul l
  have hb := (EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ Φ.admissibleMultiplicityFamilies).1
  have ho := isOpposite_f_h (l • σ.X') 0
  rw [EquivariantFamilyData.shiftedVertexProduct, oppositeCandidate, map_box_smul_of_cancels_on_steps σ.S.d hc.eval_pairing_cancels.symm hb.symm, ← hc.2,
    map_box_smul_of_cancels_on_steps σ.S.d hc.eval_pairing_cancels.symm h.scaled_pair_cancels_input.symm, ← hc.2,
    (ho.symm.smul _).box_opposite_cancel (ho.compatible_smul_pair (scaled_cancelsAt_map hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem opposite_candidate_fixed (g : finitaryGL p) : σ.S.src.a.toFiltration3 (reindexHom p succEmbedding g) (oppositeCandidate l u) = oppositeCandidate l u := by
  rw [oppositeCandidate, WeightedCopies.action_box, WeightedCopies.arithmeticAction_smul_apply, h.fixed, WeightedCopies.action_reindexSucc_h_zero]

theorem mapped_base_opposite_candidate : Filtration2.IsOpposite (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) := by
  have ho := isOpposite_f_h (l • σ.X') 0
  rw [h.map_shift_formulas.1, h.map_shift_formulas.2]
  exact (ho.smul _).box h.mapped_vertex_opposite_mapped_input (ho.compatible_smul_pair (scaled_cancelsAt_map (scaled_pair_cancels_shifted_vertex Φ)) _)
    (ho.compatible_smul_pair (scaled_cancelsAt_map h.scaled_pair_cancels_input) _)

theorem base_opposite_candidate : Filtration2.IsOpposite Φ.b (oppositeCandidate l u) := opposite_of_toFiltration_opposite σ.S.d.toDimensionPreservingMap h.mapped_base_opposite_candidate

theorem mapped_pair_cancels_weight (δ : GaloisWeightFamily) :
    Filtration2.CancelsOnSteps (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) ((σ.B.weight3 δ).f 1) := by
  have hP := isOpposite_f_h (σ.B.weight3 δ) 1
  have kf : ∀ γ, (σ.B.weight3 δ).cancelsAt 1 ((σ.B.weight3 γ).f 0) := fun γ =>
    (σ.B.realizations_compatible γ δ).cancelsOnSteps_F (admissible_coordForm 1) (by simp) (e_ne_zero2 0) (.inl (by simp))
  have hWeightCancelsAtOne : ∀ γ, (σ.B.weight3 δ).cancelsAt 1 ((σ.B.weight3 γ).h 0) := fun γ =>
    (σ.B.realizations_compatible γ δ).cancelsAt_h_of_ne _ (by norm_num)
  have el := σ.B.realize_const_eqv_smul l
  have kl : (σ.B.weight3 δ).cancelsAt 1 (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) :=
    ((σ.constant_weight_fiber_decomposition h.level_mem Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.weight3 δ).cancelsAt 1 (σ.S.d.toFiltration3 Φ.b) := by
    rw [h.map_shift_formulas.1, ← el.1]
    exact hP.compatible_box kl (hP.compatible_smul (kf (GaloisWeightFamily.const l)) _)
  have k₂ : (σ.B.weight3 δ).cancelsAt 1 (σ.S.d.toFiltration3 (oppositeCandidate l u)) := by
    rw [h.map_shift_formulas.2, ← el.2, h.comm_eq, ProfileRealization.level2]
    exact hP.compatible_box (hP.compatible_box (kf (GaloisWeightFamily.const l).extendedProfile3) (hWeightCancelsAtOne (GaloisWeightFamily.const l).roundingDeficit))
      (hP.compatible_smul (hWeightCancelsAtOne (GaloisWeightFamily.const l)) _)
  exact (cancelsOnSteps_swap_opposite_pairs h.mapped_base_opposite_candidate hP k₁ k₂).1

theorem base_pair_cancels_compatible_steps {G : EquivariantFiltrationPair σ.S.src.a} (hc : Compatible3 σ.X G) (hG : Φ.HasDefectBound G 0)
    (hu : G.cancelsAt 1 u) :
    Filtration2.CancelsOnSteps Φ.b (oppositeCandidate l u) (G.f 1) ∧ Filtration2.CancelsOnSteps Φ.b (oppositeCandidate l u) (G.h 1) := by
  have ho := isOpposite_f_h G 1
  have hGCancelsAtB : G.cancelsAt 1 Φ.b := by
    simpa using ((EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ hG).2 (e p 0) (coordForm2 p 0) (admissible_coordForm 0) (by simp)).1
  have hGCancelsAtScaled : G.cancelsAt 1 (oppositeCandidate l u) :=
    ho.compatible_box hu (ho.compatible_smul (ho.compatible_smul (hc.cancelsAt_h_of_ne G zero_ne_one) l) _)
  exact cancelsOnSteps_swap_opposite_pairs h.base_opposite_candidate ho hGCancelsAtB hGCancelsAtScaled

theorem cancellation_and_gram_nonneg {z : σ.S.src.M.F} (hf : pairing2 z ((l • σ.X).f 0) = 0)
    (hh : pairing2 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ pairing2 z Φ.shiftedVertexProduct) (h₂ : 0 ≤ pairing2 z u) : Filtration2.CancelsOnSteps Φ.b (oppositeCandidate l u) z ∧ 0 ≤ pairing2 z (oppositeCandidate l u) := by
  have ho := isOpposite_f_h (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).box_opposite_cancel
    (ho.compatible_smul_pair (EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ Φ.admissibleMultiplicityFamilies).1 _).symm
  have i₁ := inner_box_left_of_compatible z Φ.shiftedVertexProduct ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := inner_box_left_of_compatible z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [EquivariantFamilyData.shiftedVertexProduct] at h₁ i₁
  rw [e, inner_smul_right2, hf] at i₁
  rw [inner_smul_right2, hh, ← oppositeCandidate] at i₂
  exact ⟨h.base_opposite_candidate.cancels_of_le_either (by linarith), by linarith⟩

theorem map_H_zero_box_add_eq_weight_f_one {T : admissibleDefect K (finitaryGL p)} (E : Ext (σ.S.upper_companion (reindexHom p succEmbedding)) T)
    {c : EquivariantDimensionMap (σ.S.src.a.comp (reindexHom p succEmbedding)) T.src.a}
    (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b (E.i.toFiltration3 (oppositeCandidate l u)))
    (hd : ∀ x, pairing2 (σ.S.d.toFiltration3 x) (σ.S.d.toFiltration3 Φ.b) ≤ pairing2 x Φ.b →
      Filtration2.CancelsOnSteps (σ.S.d.toFiltration3 Φ.b) (σ.S.d.toFiltration3 (oppositeCandidate l u)) (σ.S.d.toFiltration3 x) →
        T.d.toFiltration3 (c.toFiltration3 x) = E.i'.toFiltration3 (σ.S.d.toFiltration3 x)) :
    T.d.toFiltration3 (c.toFiltration3 Φ.H₀ ⊞₂ E.i.toFiltration3 (oppositeCandidate l u)) = E.i'.toFiltration3 ((σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.constant_weight_fiber_decomposition h.level_mem Φ
  have ho := h.mapped_base_opposite_candidate
  have hConstCompatible := h.mapped_pair_cancels_weight (GaloisWeightFamily.const l).roundedProfile
  have hBoxCompatible := ho.compatible_box ho.compatible_left hConstCompatible
  rw [← hH] at hBoxCompatible
  have e₁ := hd Φ.H₀ hip.le hBoxCompatible
  have e₂ : T.d.toFiltration3 (E.i.toFiltration3 (oppositeCandidate l u)) = E.i'.toFiltration3 (σ.S.d.toFiltration3 (oppositeCandidate l u)) := E.comm _
  have a₁ := hc.of_equiv2.inner_opposite_eq_neg (hc.eval_pairing_cancels Φ.H₀)
  rw [hc.inner_eq_integral_mul] at a₁
  have hle : pairing2 (T.d.toFiltration3 (c.toFiltration3 Φ.H₀)) (T.d.toFiltration3 (E.i.toFiltration3 (oppositeCandidate l u))) ≤
      pairing2 (c.toFiltration3 Φ.H₀) (E.i.toFiltration3 (oppositeCandidate l u)) := by
    rw [e₁, e₂, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, gram_mapFiltration, ho.inner_opposite_eq_neg hBoxCompatible, hip]
    exact a₁.ge
  refine (toFiltration_box_of_gram_le T.d.toDimensionPreservingMap hle).trans ?_
  show T.d.toFiltration3 _ ⊞₂ T.d.toFiltration3 _ = _
  rw [e₁, e₂, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, ← isoTransfer_add, hH, box_comm (σ.S.d.toFiltration3 Φ.b),
    ho.box_opposite_cancel hConstCompatible]

theorem exists_rounded_family :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext (σ.S.upper_companion (reindexHom p succEmbedding)) T) (Q : VectorFiltrationSystem T.src.a),
    (∀ v ≠ 0, T.d.toFiltration3 (Q.F v) = E.i'.toFiltration3 ((σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).F (embedVector succEmbedding v))) ∧
    (p ^ 2 + 1) * norm2 (Q.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => Q.F (projectiveVector s)) ^ 2 ∧
    (∀ G, Compatible3 σ.X G → Φ.HasDefectBound G 0 → G.cancelsAt 1 u → Q.HasDefectBound ((G.upper_companion succEmbedding).transfer3 E.i)) ∧
    ∀ z, pairing2 z ((l • σ.X).f 0) = 0 → pairing2 z ((l • σ.X).h 0) = 0 → 0 ≤ pairing2 z Φ.H₀ → 0 ≤ pairing2 z Φ.shiftedVertexProduct →
      0 ≤ pairing2 z u → 0 ≤ pairing2 (E.i.toFiltration3 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    exists_ext_compat_pair (σ.S.upper_companion (reindexHom p succEmbedding)) Φ.b (oppositeCandidate l u) h.mapped_base_opposite_candidate Φ.action_b_eq h.opposite_candidate_fixed
  obtain ⟨Q, hQ, -, hStarEq, -, hCases⟩ := EquivariantFamilyData.exists_rounded_family Φ σ.S.src.one (σ.constant_weight_fiber_decomposition h.level_mem Φ).1.le
    c hc fun g => (E.i.toFiltration_equivariant g _).symm.trans (congrArg E.i.toFiltration3 (h.opposite_candidate_fixed g))
  have h0 : T.d.toFiltration3 (Q.F (e p 0)) = E.i'.toFiltration3 ((σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 1) := by
    rw [hQ]
    exact h.map_H_zero_box_add_eq_weight_f_one E hc hd
  refine ⟨T, E, Q, fun v hv => ?_, hStarEq, fun G hMonoEq hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := WeightedCopies.exists_move_weighted_copies hv
    rw [← Q.F_equivariant2 g _ (e_ne_zero2 0), EquivariantDimensionMap.toFiltration_equivariant, h0, ← EquivariantEmbedding.toFiltration_equivariant]
    congr 1
    exact WeightedCopies.action_reindexSucc_f_succ _ g 0
  · obtain ⟨G', hGPrimeProperty, hGPrimeAux⟩ := hCases G hG
    obtain ⟨k₁, k₂⟩ := h.base_pair_cancels_compatible_steps hMonoEq hG hu
    rw [VectorFiltrationSystem.HasDefectBound, cancelsAt, cancelsAt, hGPrimeProperty.1, hGPrimeProperty.2,
      hci ((G.upper_companion succEmbedding).f 0) (by rw [EquivariantFiltrationPair.reindex_f]; simpa using k₁),
      hci ((G.upper_companion succEmbedding).h 0) (by rw [EquivariantFiltrationPair.reindex_h]; simpa using k₂)] at hGPrimeAux
    exact hGPrimeAux
  · obtain ⟨hzCondition, nz⟩ := h.cancellation_and_gram_nonneg hf hh hbl hu
    rw [hQ, ← hci z hzCondition]
    have i₁ := inner_box_left_of_compatible (c.toFiltration3 z) (c.toFiltration3 Φ.H₀) (E.i.toFiltration3 (oppositeCandidate l u))
    have i₂ : pairing2 z Φ.H₀ ≤ pairing2 (c.toFiltration3 z) (c.toFiltration3 Φ.H₀) := gram_le_gram_toFiltration c.toDimensionPreservingMap z Φ.H₀
    have i₃ : pairing2 (c.toFiltration3 z) (E.i.toFiltration3 (oppositeCandidate l u)) = pairing2 z (oppositeCandidate l u) := by
      rw [hci z hzCondition]
      exact gram_mapFiltration _ _ _ _
    linarith

end WeightedStepFiberCompatibility

end AuxiliaryTheory.PrimeCoordinates.PushLemmas
