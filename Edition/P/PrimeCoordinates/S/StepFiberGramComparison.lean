/- Reading edition
Constructs paired step fibers with quantitative Gram comparisons for finite compatible
families and for equivariant maps satisfying affine compatibility and cancellation
hypotheses.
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
    ∃ (Φ : StepFiber (𝒢 i₀) ε) (Ψ : StepFiber (𝒢 i₀).dualValuation ε), Φ.BoundedTensorSublattice ε ∧ (∀ i, Φ.HasDefectBound (𝒢 i) ε) ∧
      pairing2 Ψ.sig Ψ.shiftedVertexProduct - ε ≤ pairing2 Φ.sig (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compatible3 X (𝒢 i) := h i₀
  obtain ⟨η, hη, nonneg_of_cut_nonneg_min_transitive⟩ := exists_truncated_step_projections hM hc h hε Finset.univ hε
  obtain ⟨j₁, thresholdLeft, fibre⟩ := exists_uniform_approx_step_fiber hM X hη
  obtain ⟨j₂, thresholdRight, fibreRight⟩ := exists_uniform_approx_step_fiber hM X.dualValuation hε
  set B := norm2 X.dualValuation.vectorStarAtInfinity + ε + (p + 1) / 2 * norm2 (X.dualValuation.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (normOf_nonneg _) hε)
    (mul_nonneg (by positivity) (normOf_nonneg _))
  obtain ⟨ϱ, hRhoBound, j, hj, j', hj', θ', hInt2, controlled_approx_of_same_point⟩ := exists_scales_jet_pushforward_dist_le (p := p) hM (primeFieldProjectivePoints p K) (extendProjectiveFamily p X.coordinateSetoid) (first_two_slots_structure X)
    (isOpposite_f_h X 1).symm (forall_mem_prime_projective_image fun s => by rw [extend_apply_projective_embedding]; exact (X.compatible_refl.cancels_plane_projective_values s).1)
    (div_pos hε hB) (max j₁ j₂) (max thresholdLeft thresholdRight)
  obtain ⟨Φ₀, H₀, pos, -, bounded_images_form_sublattice⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hRhoBound) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hPsiMem2, pos', -, -⟩ := fibreRight j (le_of_max_le_right hj) ϱ (le_of_max_le_right hRhoBound) θ' hInt2
  rw [← projective_sum_eq_support_limit, ← corrected_basis_value_eq_graded_jet hM, ← swapped_basis_value_eq_graded_jet hM, ← H₀, ← hPsiMem2, ← StepFiber.sig, ← StepFiber.sig] at controlled_approx_of_same_point
  obtain ⟨Φ, D, cut, small⟩ := nonneg_of_cut_nonneg_min_transitive Φ₀
  refine ⟨Φ, Ψ, step_bound_mono (cut.bounded_images_form_sublattice 0 bounded_images_form_sublattice) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.defect_quadratic_bound fun k => cancels_zero_V_pair_of_compatible (h i k)).trans (defect_V_nonpos_of_compatible pos (hc i))
    have two := (cut.defect_quadratic_bound fun k => cancels_zero_of_compatible (h i k) 2).trans (vectorJet_defect_two_nonpos pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [defect_one_le_zero_add_V (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct
    have admissibleMultiplicityFamilies : ∀ i, (𝒢 i).cancelsAt 0 u := fun i => cancels_zero_swapped_shifted pos' (hc i)
    have intersectionValSum := gram_le_pushforward_gram _ (rounded_pair_cancels_on_steps (p := p) X.of_equiv2 j' 0 ϱ (admissibleMultiplicityFamilies i₀)) (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)
    have profile_le_add_abs := inner_sub_le_norm_mul_dist u ((primePowerCell p X.of_equiv2 j' 0 ϱ).pushforward2.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) Φ₀.sig
    have err : norm2 u * dist ((primePowerCell p X.of_equiv2 j' 0 ϱ).pushforward2.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, normFromZero_action]
      exact (mul_le_mul (norm_shifted_le Ψ) controlled_approx_of_same_point dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [inner_comm u, inner_comm u] at profile_le_add_abs
    rw [cut.sig hc (defect_V_nonpos_of_compatible pos X.compatible_refl), ← gram_action2 a (swapCoords p 0 1)]
    linarith [cut.inner_add_inner_nonpos admissibleMultiplicityFamilies Φ₀.sig]
theorem exists_step_fibers_map_gram_bound (hM : M.mass2 = 1) (d : EquivariantDimensionMap a b) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (hX : d.AffineCompatible X X')
    (z : N.F) (hz : Filtration2.CancelsOnSteps X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : StepFiber X ε) (Ψ : StepFiber X.dualValuation ε), (∀ Z, Φ.SlotIndex ε Z) ∧ (∀ Y, Φ.CoordIndex ε Y) ∧ (∀ Z, Ψ.SlotIndex ε Z) ∧
      (∀ Y, Ψ.CoordIndex ε Y) ∧ pairing2 (d.toFiltration3 (a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) z - ε ≤ pairing2 (d.toFiltration3 Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := affine_compatible_map_V hX
  obtain ⟨rho5, Fibre⟩ := exists_shifts_gram_jet_le hM (first_two_slots_structure X) (isOpposite_f_h X 1).symm (primeFieldInterp X.coordinateSetoid) (cancels_on_steps_genericFiber X) (0 : K)
    d.toDimensionPreservingMap (hV ▸ hV' ▸ X'.opposite_V :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, thresholdLeft, fibre⟩ := exists_uniform_approx_step_fiber hM X hε
  obtain ⟨j₂, thresholdRight, fibreRight⟩ := exists_uniform_approx_step_fiber hM X.dualValuation hε
  obtain ⟨θ, hθ, θ', hInt2, le⟩ := Fibre (max rho5 (max thresholdLeft thresholdRight)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, hPhiMem2, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left thresholdLeft thresholdRight)) θ hθ
  obtain ⟨Ψ, hPsiMem2, pos', var', -⟩ := fibreRight _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right thresholdLeft thresholdRight)) θ' hInt2
  rw [← corrected_basis_value_eq_graded_jet hM, ← swapped_basis_value_eq_graded_jet hM, ← hPhiMem2, ← hPsiMem2] at le
  exact ⟨Φ, Ψ, fun Z => slot_mono (pos Z) hε.le, var, fun Z => slot_mono (pos' Z) hε.le, var', le⟩

end AuxiliaryTheory.PrimeCoordinates
