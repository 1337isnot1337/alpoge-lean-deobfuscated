/- Reading edition
For M.mass2 = 1 over algebraically closed K, builds fibers Φ and dual Ψ via
graded-jet estimates and truncation, giving defect or index and swapped pairing2
bounds for finite Compatible3 families and MapsBasePair maps on step-canceling z.
-/

module

public import P.PrimeCoordinates.A.ApproximateStepFibersFromGradedJets
public import P.PrimeCoordinates.G.GradedJetApproximationAcrossScales
public import P.PrimeCoordinates.S.StepFiberNormIdentities
import P.PrimeCoordinates.S.SplitDataDefectReduction
import P.PrimeCoordinates.P.PushforwardDefectAndPlaneBounds
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair VectorJetEstimates ResidualDecomposition DefectReduction
variable [IsAlgClosed K]
theorem exists_step_fibers_with_defect_bounds (hM : M.mass2 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantFiltrationPair a)
    (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFamilyData (𝒢 i₀) ε) (Ψ : EquivariantFamilyData (𝒢 i₀).dual ε), Φ.HasUniversalPairingLowerBound ε ∧ (∀ i, Φ.HasDefectBound (𝒢 i) ε) ∧
      pairing2 Ψ.sig Ψ.shiftedVertexProduct - ε ≤ pairing2 Φ.sig (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compatible3 X (𝒢 i) := h i₀
  obtain ⟨η, hη, hTruncProj⟩ := exists_split_reducing_defects_finset hM hc h hε Finset.univ hε
  obtain ⟨j₁, threshold2, fibre⟩ := exists_uniform_approx_step_fiber hM X hη
  obtain ⟨j₂, dualThreshold, fibreRight⟩ := exists_uniform_approx_step_fiber hM X.dual hε
  set B := norm2 X.dual.vectorStarAtInfinity + ε + (p + 1) / 2 * norm2 (X.dual.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (normOf_nonneg _) hε)
    (mul_nonneg (by positivity) (normOf_nonneg _))
  obtain ⟨ϱ, hScale, j, hj, j', hj', θ', hThetaCondition, hJetDistLe⟩ := exists_scales_jet_pushforward_dist_le (p := p) hM (primeFieldProjectivePoints p K) (extendProjectiveFamily p X.projectiveHalfBoxSum) (first_two_slots_structure X)
    (isOpposite_f_h X 1).symm (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact (X.compatible_refl.cancels_plane_projective_values s).1)
    (div_pos hε hB) (max j₁ j₂) (max threshold2 dualThreshold)
  obtain ⟨Φ₀, H₀, pos, -, hUnivPairingBound⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hScale) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hPsiBasisEq, pos', -, -⟩ := fibreRight j (le_of_max_le_right hj) ϱ (le_of_max_le_right hScale) θ' hThetaCondition
  rw [← projective_sum_eq_support_limit, ← corrected_basis_value_eq_graded_jet hM, ← swapped_basis_value_eq_graded_jet hM, ← H₀, ← hPsiBasisEq, ← EquivariantFamilyData.sig, ← EquivariantFamilyData.sig] at hJetDistLe
  obtain ⟨Φ, D, cut, small⟩ := hTruncProj Φ₀
  refine ⟨Φ, Ψ, step_bound_mono (cut.preserves_pairing_lower_bound 0 hUnivPairingBound) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.cancellation_defect_le fun k => cancels_zero_V_pair_of_compatible (h i k)).trans (defect_V_nonpos_of_compatible pos (hc i))
    have two := (cut.cancellation_defect_le fun k => cancels_zero_of_compatible (h i k) 2).trans (vectorJet_defect_two_nonpos pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [defect_one_le_zero_add_V (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct
    have hZeroToU : ∀ i, (𝒢 i).cancelsAt 0 u := fun i => cancels_zero_swapped_shifted pos' (hc i)
    have hPushforwardGramLe := gram_le_pushforward_gram _ (rounded_pair_cancels_on_steps (p := p) X.isOpposite_base j' 0 ϱ (hZeroToU i₀)) (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)
    have hInnerSubLe := inner_sub_le_norm_mul_dist u ((primePowerCell p X.isOpposite_base j' 0 ϱ).pushforward2.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) Φ₀.sig
    have err : norm2 u * dist ((primePowerCell p X.isOpposite_base j' 0 ϱ).pushforward2.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, normFromZero_action]
      exact (mul_le_mul (norm_shifted_le Ψ) hJetDistLe dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [inner_comm u, inner_comm u] at hInnerSubLe
    rw [cut.sig hc (defect_V_nonpos_of_compatible pos X.compatible_refl), ← gram_action2 a (swapCoords p 0 1)]
    linarith [cut.pairing_le_pairing_toFiltration hZeroToU Φ₀.sig]
theorem exists_step_fibers_map_gram_bound (hM : M.mass2 = 1) (d : EquivariantDimensionMap a b) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (hX : d.MapsBasePair X X')
    (z : N.F) (hz : Filtration2.CancelsOnSteps X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFamilyData X ε) (Ψ : EquivariantFamilyData X.dual ε), (∀ Z, Φ.HasPairingLowerBound ε Z) ∧ (∀ Y, Φ.HasThresholdUpperBound ε Y) ∧ (∀ Z, Ψ.HasPairingLowerBound ε Z) ∧
      (∀ Y, Ψ.HasThresholdUpperBound ε Y) ∧ pairing2 (d.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) z - ε ≤ pairing2 (d.toFiltration3 Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := mapsBasePair_V hX
  obtain ⟨shiftThreshold, hShiftGram⟩ := exists_shifts_gram_jet_le hM (first_two_slots_structure X) (isOpposite_f_h X 1).symm (primeFieldInterp X.projectiveHalfBoxSum) (cancels_on_steps_genericFiber X) (0 : K)
    d.toDimensionPreservingMap (hV ▸ hV' ▸ X'.opposite_V :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, threshold2, fibre⟩ := exists_uniform_approx_step_fiber hM X hε
  obtain ⟨j₂, dualThreshold, fibreRight⟩ := exists_uniform_approx_step_fiber hM X.dual hε
  obtain ⟨θ, hθ, θ', hThetaCondition, le⟩ := hShiftGram (max shiftThreshold (max threshold2 dualThreshold)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, hPhiBasisEq, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left threshold2 dualThreshold)) θ hθ
  obtain ⟨Ψ, hPsiBasisEq, pos', var', -⟩ := fibreRight _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right threshold2 dualThreshold)) θ' hThetaCondition
  rw [← corrected_basis_value_eq_graded_jet hM, ← swapped_basis_value_eq_graded_jet hM, ← hPhiBasisEq, ← hPsiBasisEq] at le
  exact ⟨Φ, Ψ, fun Z => hasPairingLowerBound_mono (pos Z) hε.le, var, fun Z => hasPairingLowerBound_mono (pos' Z) hε.le, var', le⟩

end AuxiliaryTheory.PrimeCoordinates
