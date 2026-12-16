/- Reading edition
Constructs an energy lift whose shifted step at six equals a cut of the three-point fibre
interpolant of an indicator lift.
-/

module

public import P.PrimeCoordinates.S.ShiftedStepFibreInterpolationPart2

import P.PrimeCoordinates.T.TaggedLimitSymmetrySplittingPart2
import P.PrimeCoordinates.G.GeneratorPencilsAndCoordinateReductionPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}
  [W.IsDense]

theorem GrowthActionCompatibility.exists_energy_lift_of_indicator_lift (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : joinShiftedUnit η l ⊆ S) {x : LevelFunction W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (upperThreshold η l) (energy η l) q ∧ ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
      cut2 W (doubleLowerThreshold η l)
              (fibreInterp p (zeroTwoThreePoints p) (component2 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        component2 q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨branchWeights, hBranchWeights, hb⟩ := DigitPartitions.exists_branchWeights h
  obtain ⟨g, hg⟩ := DigitPartitions.exists_base (j := j) h
  have hu := DigitPartitions.saturated_of_lift_base h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := DigitPartitions.exists_limit_of_cauchy h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := DigitPartitions.nondegenerate_basis_pair g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := Uniform2.conj_pair h₀ hE
  have hG' := (DigitPartitions.symmetric_up h hG).eqv.smul
  have hF : Invariant2 (DigitPartitions.inputCoord p j 0) (stabilizerProj (DigitPartitions.inputCoord p j 0) Φ) :=
    CompleteCATZeroSpace.proj_mem ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) Φ
  have hl := hq.box_add_rows_eq_of_projective_direction h hG h₀ _ (DigitPartitions.isUnit_pencilMatrix h) (6 : ZMod p)
    (show slotCompression p 0 (DigitPartitions.liftDigit j (6 : ZMod p)) = 6 * slotCompression p 0 1 by
      rw [DigitPartitions.slotCompression_zero_one, mul_one]; exact DigitPartitions.digit_zero_cast_val 6)
  rw [← ProjectiveGram.smul_shifted_step_eq_rename hq.symmetric2.eqv (hG' _) h₀, ← hl, hg.stepIntegral_eq_zero, hg.ratio_pencilMatrix_one,
    (orbit_extension_eqv_and_base (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 DigitPartitions.nondegenerate_input_and_two).1).1 hF).2]
  rw [show component2 x _ (rename2 σ _) (rename2 σ _) = fun v => σ • component2 x _ _ _ v from
    funext fun v => (ProjectiveGram.smul_shifted_step_eq_rename hx.symmetric2.eqv (hG' _) h₀ σ v).symm, ← smul_projective_op,
    ← smul_weight_cut _ (Invariant2.fixed_by_finite_coord_stabilizer hu.fix (nondegenerate_pair_iff.1 DigitPartitions.nondegenerate_input_and_two).1.1),
    hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), MetricCone.box_comm, ← hΦ.split h hG]

end AuxiliaryTheory.PrimeCoordinates
