/- Reading edition
Constructs step fibres for equivariant filtration pairs and their dual valuations with
approximate Gram inequalities involving coordinate swaps and equivariant dimension maps.
-/

module

public import P.PrimeCoordinates.S.StepFiberPencilExistence
public import P.PrimeCoordinates.P.PrimePowerJetSpaceApproximation
public import P.PrimeCoordinates.S.StepFiberGramIdentities
import P.PrimeCoordinates.D.DefectReductionSplitData
import P.PrimeCoordinates.P.PushforwardGramAndMassDefects
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair Analytic4 WeightedCopies DefectReduction
variable [IsAlgClosed K]
theorem exists_step_fibers_with_defect_bounds (hM : M.mass2 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantFiltrationPair a)
    (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFamilyData (𝒢 i₀) ε) (Ψ : EquivariantFamilyData (𝒢 i₀).dualValuation ε), Φ.BoundedTensorSublattice ε ∧ (∀ i, Φ.HasDefectBound (𝒢 i) ε) ∧
      pairing2 Ψ.sig Ψ.shiftedVertexProduct - ε ≤ pairing2 Φ.sig (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compatible3 X (𝒢 i) := h i₀
  have hβ : Filtration2.IsOpposite (X.h 1) (X.f 1) := (isOpposite_f_h X 1).symm
  obtain ⟨η, hη, hEtaBound⟩ := exists_truncated_step_projections hM hc h hε Finset.univ hε
  obtain ⟨j₁, hIdx4, integrableShift⟩ := exists_uniform_approx_step_fiber hM X hη
  obtain ⟨j₂, hDualIdx, integrablePt⟩ := exists_uniform_approx_step_fiber hM X.dualValuation hε
  obtain ⟨B, hB, hBBound⟩ : ∃ B > 0, norm2 X.dualValuation.vectorStarAtInfinity + ε + (p + 1) / 2 * norm2 (X.dualValuation.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, hRhoBound, j, hj, j', hj', θ', hThetaCondition, hPhiSpec⟩ := exists_scales_jet_pushforward_dist_le hM (primeFieldProjectivePoints p K) (extendProjectiveFamily p X.coordinateSetoid) (first_two_slots_structure X)
    hβ (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact (X.compatible_refl.cancels_plane_projective_values s).1)
    (div_pos hε hB) (max j₁ j₂) (max hIdx4 hDualIdx)
  obtain ⟨Φ₀, hPhiZeroMem, hPhiZeroBound, -, hPhiZeroSpec⟩ := integrableShift j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hRhoBound) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, hPsiCancel, -⟩ := integrablePt j (le_of_max_le_right hj) ϱ (le_of_max_le_right hRhoBound) θ' hThetaCondition
  obtain ⟨Φ, D, cut, small⟩ := hEtaBound Φ₀
  refine ⟨Φ, Ψ, step_bound_mono (cut.bounded_images_form_sublattice 0 hPhiZeroSpec) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [defect_one_le_zero_add_V (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.cancellation_defect_le fun k => cancels_zero_V_pair_of_compatible (h i k), defect_V_nonpos_of_compatible hPhiZeroBound (hc i)]
    · linarith [cut.cancellation_defect_le fun k => cancels_zero_of_compatible (h i k) 2, vectorJet_defect_two_nonpos hPhiZeroBound (hc i)]
  have hd : dist ((primePowerCell p X.of_equiv2 j' 0 ϱ).pushforward2.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, EquivariantFamilyData.sig, EquivariantFamilyData.H₀, hPhiZeroMem, corrected_basis_value_eq_graded_jet hM X, EquivariantFamilyData.sig, EquivariantFamilyData.H₀, hΨ, swapped_basis_value_eq_graded_jet hM X hβ]
    exact hPhiSpec
  set c := primePowerCell p X.of_equiv2 j' 0 ϱ
  set u := a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct
  set w := a.toFiltration3 (swapCoords p 0 1) Ψ.sig
  have hn : norm2 u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [normFromZero_action a (swapCoords p 0 1) Ψ.shiftedVertexProduct, norm_shifted_le Ψ]) hε.le
  rw [← gram_action2 a (swapCoords p 0 1), cut.sig hc (defect_V_nonpos_of_compatible hPhiZeroBound X.compatible_refl)]
  linarith [gram_le_pushforward_gram c (rounded_pair_cancels_on_steps X.of_equiv2 j' 0 ϱ (cancels_zero_swapped_shifted hPsiCancel (hc i₀))) w, inner_comm u Φ₀.sig,
    inner_sub_le_norm_mul_dist u (c.pushforward2.toFiltration3 w) Φ₀.sig, inner_comm u (c.pushforward2.toFiltration3 w), mul_le_mul_of_nonneg_left hd
    (normOf_nonneg u), cut.inner_add_inner_nonpos (fun i => cancels_zero_swapped_shifted hPsiCancel (hc i)) Φ₀.sig]

theorem exists_step_fibers_map_gram_bound (hM : M.mass2 = 1) (d : EquivariantDimensionMap a b) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b}
    (hX : d.AffineCompatible X X') (z : N.F) (hz : Filtration2.CancelsOnSteps X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFamilyData X ε) (Ψ : EquivariantFamilyData X.dualValuation ε), (∀ Z, Φ.SlotIndex ε Z) ∧ (∀ Y, Φ.CoordIndex ε Y) ∧ (∀ Z, Ψ.SlotIndex ε Z) ∧
      (∀ Y, Ψ.CoordIndex ε Y) ∧ pairing2 (d.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) z - ε ≤ pairing2 (d.toFiltration3 Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := affine_compatible_map_V hX
  have ho := X'.opposite_V
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨hOn, off⟩ := exists_shifts_gram_jet_le hM (first_two_slots_structure X) (isOpposite_f_h X 1).symm _ (cancels_on_steps_genericFiber X) (0 : K)
    d.toDimensionPreservingMap ho z hz hε
  obtain ⟨j₁, hIdx4, integrableShift⟩ := exists_uniform_approx_step_fiber hM X hε
  obtain ⟨j₂, hDualIdx, integrablePt⟩ := exists_uniform_approx_step_fiber hM X.dualValuation hε
  obtain ⟨θ, hθ, θ', hThetaCondition, hle⟩ := off (max hOn (max hIdx4 hDualIdx)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := integrableShift _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, hPsiCancel, hPsiBound, -⟩ := integrablePt _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' hThetaCondition
  refine ⟨Φ, Ψ, fun Z => slot_mono (pos Z) hε.le, var, fun Z => slot_mono (hPsiCancel Z) hε.le, hPsiBound, ?_⟩
  rw [EquivariantFamilyData.sig, EquivariantFamilyData.sig, EquivariantFamilyData.H₀, EquivariantFamilyData.H₀, hΦ, hΨ, corrected_basis_value_eq_graded_jet hM X, swapped_basis_value_eq_graded_jet hM X (isOpposite_f_h X 1).symm]
  exact hle

end AuxiliaryTheory.PrimeCoordinates
