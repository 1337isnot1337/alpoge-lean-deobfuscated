/- Reading edition
Start with a lift of the constant l′ on the measurable set S, extended by zero. A
Cauchy limit and a change of coordinates give a lift of the restricted tent weight.
On uniform pairs its sum at 6 agrees with the specified cut of the interpolant.
-/

import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation
import P.Arithmetic.T.TaggedLimitSwapSplitLift

section
open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l η' l' :
    ℝ} {G : LevelFunction W j} [W.IsDense]

theorem exists_lift_cut_shifted_step (O : GrowthActionCompatibility D η l G) (h : PrimeCoordinates.WindowParams p η l)
    (hG : Good D η l j G) (h' : PrimeCoordinates.WindowParams p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : LevelFunction W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (upperThreshold η' l') (S.indicator (tentWeight η' l')) q ∧ ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
      cut2 W (doubleLowerThreshold η' l') (fibreInterp p (zeroTwoThreePoints p) (projectivePairSum x (fun E =>
          l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        projectivePairSum q (fun E => upperThreshold η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨branchWeights, hBranchWeights, hb⟩ := PrimeCoordinates.DigitPartitions.exists_branchWeights h'
  obtain ⟨g, hg⟩ := PrimeCoordinates.DigitPartitions.exists_base (j := j) h
  let K : LocalConstruction.MeasurableCutSet := ⟨S, hS⟩
  have hu := CoordinateModels.TaggedMatrixLimits2.saturated_of_lift_base h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := LocalConstruction.exists_limit_of_cauchy (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have hBasisPairUnif := PrimeCoordinates.DigitPartitions.nondegenerate_basis_pair g zero_ne_one
  have base := hq.box_add_rows_eq_of_projective_direction h hG hBasisPairUnif _
      (PrimeCoordinates.DigitPartitions.isUnit_pencilMatrix h) (6 : ZMod p)
    ((PrimeCoordinates.DigitPartitions.digit_zero_cast_val 6).trans ((mul_one _).symm.trans
        (congrArg _ PrimeCoordinates.DigitPartitions.basePDigit_zero_one.symm)))
  have fix : Invariant2 (PrimeCoordinates.DigitPartitions.inputCoord p j 0) (stabilizerProj
      (PrimeCoordinates.DigitPartitions.inputCoord p j 0) Φ) := (subcone_projection_estimates
      (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  rw [hg.coordLinearCombination_pencil_zero, hg.coordLinearCombination_pencil_one, (orbit_extension_eqv_and_base
      (PrimeCoordinates.DigitPartitions.generalPosition_inputCoord 0).uniform fix).2,
      box_comm, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := PrimeCoordinates.DigitPartitions.exists_renaming_of_uniform hBasisPairUnif hE
  obtain rfl : rename2 σ (evenLinearForm (basisImage g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : rename2 σ (evenLinearForm (basisImage g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : LevelFunction W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • projectivePairSum x (fun E => c • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) s =
        projectivePairSum x (fun E => c • G.up (j + 1) E) (rename2 σ (evenLinearForm (basisImage g 0))) (rename2 σ
            (evenLinearForm (basisImage g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := uniform_pair_iff.1 (nondegenerate_shear hBasisPairUnif s).1
    rw [projectivePairSum, smul_box2, hx σ _ u, (PrimeCoordinates.DigitPartitions.symmetric_smul
        (PrimeCoordinates.DigitPartitions.symmetric_up h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.symmetric2.eqv, ← (hΦ.cut (hΦ.invariant_digitCoordPair h hG)).trans base,
    smul_weight_cut σ (hu.fix.fixed_by_finite_coord_stabilizer (PrimeCoordinates.DigitPartitions.generalPosition_pair
        zero_ne_one).uniform.1), smul_projective_op]
  simp only [move _ hx.symmetric2.eqv]

end ArithmeticCore.E.PreliminaryApproximation
