/- Reading edition
Shows that under orthogonality and growth hypotheses a lift of a constant indicator
profile yields a lift with energy profile whose shifted steps match after cutting out in
weight.
-/

module

public import P.AuxiliaryBounds.P.PencilFibreInterpolationLifts

import P.AuxiliaryBounds.R.RenamingTransitivityAndTaggedMatrixLimits
import P.AuxiliaryBounds.P.PencilGeneratorChangeModP

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}
  [W.IsDense]

theorem GrowthLiftData.exists_energy_lift_of_indicator_lift (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : joinShiftedUnit η l ⊆ S) {x : DigitFamily W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (upperThreshold η l) (energy η l) q ∧ ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
      cut2 W (doubleLowerThreshold η l)
              (fibreInterp p (zeroTwoThreePoints p) (component2 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        component2 q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨branchWeights, hBranchWeights, hb⟩ := DigitPartitions.exists_thresholdWeightSplit h
  obtain ⟨g, hg⟩ := DigitPartitions.exists_base (j := j) h
  have hu := DigitPartitions.saturated_of_lift_base h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := DigitPartitions.exists_limit_of_cauchy h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := DigitPartitions.nondegenerate_pair_evenLinearForm g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := Uniform2.conj_pair h₀ hE
  have hG' := (DigitPartitions.equivariantPolarFamily_up h hG).eqv.smul
  have hF : Invariant2 (DigitPartitions.evenBasisForm p j 0) (stabilizerProj (DigitPartitions.evenBasisForm p j 0) Φ) :=
    CompleteCATZeroSpace.proj_mem ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) Φ
  have hl := hq.box_up_eq_shifted_step_of_unit_matrix h hG h₀ _ (DigitPartitions.is_unit_base_matrix h) (6 : ZMod p)
    (show slotCompression p 0 (DigitPartitions.residueLift3 j (6 : ZMod p)) = 6 * slotCompression p 0 1 by
      rw [DigitPartitions.slot_compression_zero_one, mul_one]; exact DigitPartitions.slot_compression_zero_val_cast 6)
  rw [← Pigeonhole2.smul_shifted_step hq.symmetric2.eqv (hG' _) h₀, ← hl, hg.stepIntegral_eq_zero, hg.base_matrix_second_row_eq_input_coord_one,
    (orbit_extension_eqv_and_base (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 DigitPartitions.nondegenerate_pair_input_var_coord_two).1).1 hF).2]
  rw [show component2 x _ (rename2 σ _) (rename2 σ _) = fun v => σ • component2 x _ _ _ v from
    funext fun v => (Pigeonhole2.smul_shifted_step hx.symmetric2.eqv (hG' _) h₀ σ v).symm, ← smul_fibre_interp,
    ← smul_weight_cut _ (Invariant2.fixed_by_finite_coord_stabilizer hu.fix (nondegenerate_pair_iff.1 DigitPartitions.nondegenerate_pair_input_var_coord_two).1.1),
    hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), MetricCone.box_comm, ← hΦ.split h hG]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
