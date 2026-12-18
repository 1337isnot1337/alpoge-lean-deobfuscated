/- Reading edition
Proves that shifted steps of equivalent level functions commute with renaming, and that a
lift for a smaller window produces a lift at the upper threshold whose weighted cut
matches the shifted step.
-/

module
public import P.PrimeCoordinates.S.ShiftedStepFibreInterpolationPart2
import P.CoordinateModels.T.TaggedMatrixLimitSplitAndLiftPart2

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l η' l' : ℝ} {G : LevelFunction W j}

private theorem shifted_step_rename {q y : LevelFunction W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) (σ : RenamingGroup) :
    component2 q y (rename2 σ E₁) (rename2 σ E₂) = fun s => σ • component2 q y E₁ E₂ s := by
  funext s
  rw [eq_comm, component2, smul_box2, hq σ _ (nondegenerate_shear hE s).1.toPaired, hy σ _ (nondegenerate_shear hE s).1.snd]
  cases s <;> rfl

theorem shifted_step_eq_upper_threshold_step [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : PrimeCoordinates.WindowParameterBounds p η l)
    (hG : Good D η l j G) (h' : PrimeCoordinates.WindowParameterBounds p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : joinShiftedUnit η' l' ⊆ S) {x : LevelFunction W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (upperThreshold η' l') (energy η' l') q ∧ ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
      cut2 W (doubleLowerThreshold η' l')
              (fibreInterp p (zeroTwoThreePoints p) (component2 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        component2 q (fun E => upperThreshold η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := DigitPartitions.exists_base (j := j) h
  obtain ⟨branchWeights, hBranchWeights, hb⟩ := DigitPartitions.exists_branchWeights h'
  have hu := TaggedMatrixLimits2.saturated_of_lift_base h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := TaggedMatrixLimits2.exists_limit_of_cauchy h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := DigitPartitions.nondegenerate_basis_pair g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.conj_pair hE
  rw [shifted_step_rename hx.symmetric2.eqv (GrowthActionCompatibility.lift_smul_up_zero h hG O _).symmetric2.eqv pl, ← smul_projective_op,
    shifted_step_rename hq.symmetric2.eqv (GrowthActionCompatibility.lift_smul_up_zero h hG O _).symmetric2.eqv pl,
    ← smul_weight_cut σ (hu.fix.fixed_by_finite_coord_stabilizer DigitPartitions.nondegenerate_input_and_two.toPaired.1), hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG)]
  beta_reduce; congr 1
  rw [← hq.box_add_rows_eq_of_projective_direction h hG pl (DigitPartitions.pencilMatrix p j) (DigitPartitions.isUnit_pencilMatrix h) ((6 : ZMod p) : OnePoint _)
    (by simp only [DigitPartitions.pencilMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', DigitPartitions.slotCompression_zero_one, mul_one]
        exact DigitPartitions.digit_zero_cast_val 6)]
  simp only [LinearCombinations.linearCombination_fin_two, DigitPartitions.pencilMatrix, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.input_zero_eq_six_combo, ← hg.input_one_eq_two_combo]
  have hStabilizerProjEq : orbitExtension (DigitPartitions.inputCoord p j 0) (stabilizerProj (DigitPartitions.inputCoord p j 0) Φ) (DigitPartitions.inputCoord p j 0) = stabilizerProj _ Φ :=
    (orbit_extension_eqv_and_base (LinearCombinations.nondegenerate_basis 0) (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1).2
  rw [hStabilizerProjEq, box_comm]
  exact hΦ.split h hG

end AuxiliaryTheory.CoordinateModels
