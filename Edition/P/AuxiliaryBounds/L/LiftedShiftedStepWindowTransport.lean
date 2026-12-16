/- Reading edition
Shows shifted steps commute with relabeling, and lifts in a dense orthogonal setting
transfer from one window to a threshold window preserving cut-out shifted steps.
-/

module
public import P.AuxiliaryBounds.P.PencilFibreInterpolationLifts
import P.AuxiliaryBounds.T.TaggedMatrixLimitSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l η' l' : ℝ} {G : DigitFamily W j}

private theorem shiftedStep_rename {q y : DigitFamily W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) (σ : RenamingGroup) :
    component2 q y (rename2 σ E₁) (rename2 σ E₂) = fun s => σ • component2 q y E₁ E₂ s := by
  funext s
  rw [eq_comm, component2, smul_box2, hq σ _ (nondegenerate_shear hE s).1.of_pair_left, hy σ _ (nondegenerate_shear hE s).1.snd]
  cases s <;> rfl

theorem shiftedStep_lift_upperThreshold [W.IsDense] (O : GrowthLiftData D η l G) (h : PrimeCoordinates.WindowBounds p η l)
    (hG : Good D η l j G) (h' : PrimeCoordinates.WindowBounds p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : joinShiftedUnit η' l' ⊆ S) {x : DigitFamily W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (upperThreshold η' l') (energy η' l') q ∧ ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
      cut2 W (doubleLowerThreshold η' l')
              (fibreInterp p (zeroTwoThreePoints p) (component2 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        component2 q (fun E => upperThreshold η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := DigitPartitions.exists_base (j := j) h
  obtain ⟨branchWeights, hBranchWeights, hb⟩ := DigitPartitions.exists_thresholdWeightSplit h'
  have hu := CauchyBounds.saturated_of_lift_base h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CauchyBounds.exists_limit_of_cauchy h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := DigitPartitions.nondegenerate_pair_evenLinearForm g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.conj_pair hE
  rw [shiftedStep_rename hx.symmetric2.eqv (GrowthLiftData.lift_smul_up h hG O _).symmetric2.eqv pl, ← smul_fibre_interp,
    shiftedStep_rename hq.symmetric2.eqv (GrowthLiftData.lift_smul_up h hG O _).symmetric2.eqv pl,
    ← smul_weight_cut σ (hu.fix.fixed_by_finite_coord_stabilizer DigitPartitions.nondegenerate_pair_input_var_coord_two.of_pair_left.1), hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG)]
  beta_reduce; congr 1
  rw [← hq.box_up_eq_shifted_step_of_unit_matrix h hG pl (DigitPartitions.baseMatrix2 p j) (DigitPartitions.is_unit_base_matrix h) ((6 : ZMod p) : OnePoint _)
    (by simp only [DigitPartitions.baseMatrix2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', DigitPartitions.slot_compression_zero_one, mul_one]
        exact DigitPartitions.slot_compression_zero_val_cast 6)]
  simp only [LinearCombinations.linear_combination_fin_two, DigitPartitions.baseMatrix2, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.input_coord_zero_eq_linear_combo_six, ← hg.input_coord_one_eq_linear_combo_two]
  have hStabilizerProjEq : orbitExtension (DigitPartitions.evenBasisForm p j 0) (stabilizerProj (DigitPartitions.evenBasisForm p j 0) Φ) (DigitPartitions.evenBasisForm p j 0) = stabilizerProj _ Φ :=
    (orbit_extension_eqv_and_base (LinearCombinations.nondegenerate_even_linear_form_basis 0) (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1).2
  rw [hStabilizerProjEq, box_comm]
  exact hΦ.split h hG

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
