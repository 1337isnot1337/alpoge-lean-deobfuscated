/- Reading edition
Defines explicit level and fibre-volume bound functions from dual height jumps, verifies
uniform Fourier determination and admissible levels, and proves the resulting main bound
functions are computable.
-/

module

public import P.Arithmetic.Q.QuantitativeInputsAssembly
public import P.Arithmetic.C.ComputabilityOfGrowthAmplification
public import P.AbelianHeights.M.MainBoundAssembly
public import P.AbelianHeights.C.ContractingConeToBoundedSize
public import P.AbelianHeights.A.AssemblyStepGrowthBounds
public import P.AbelianHeights.M.ModelExistenceStepFromPresentation
public import P.AbelianHeights.M.ModularFieldGeneratedByTheta
public import P.AbelianHeights.R.RootGeneratorSizeAndGrowth
public import P.AbelianHeights.P.PaddingAndFactorialBounds
public import P.AbelianHeights.S.SelectingCharacteristicPair
public import P.AbelianHeights.C.CechVanishingStepInstance
public import P.AbelianHeights.I.IndependentSectionsStepProof
public import P.AbelianHeights.R.RegularFunctionsInputProof
public import P.AbelianHeights.U.UniformThetaRelationBounds
public import P.AbelianHeights.P.PrimitiveRecursiveBudgets
public import P.AbelianHeights.F.FourierCoefficientVanishingCriterion
public import P.AbelianHeights.C.ComputableAdmissibleThetaLevelBoundPart2
public import P.AbelianHeights.C.ComputableThetaLevelConditionsPart2

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open ArithmeticCore.V.Vojta ArithmeticCore.Specialization12

theorem uniform_fourier_determination_holds : BoundedDifferenceChartEquations.uniformFourierDetermination (fun g => 4 * dual_height_jump g) vanishingOrderSlopeBound := by
  intro g
  have hpos : 0 < dual_height_jump g := by unfold dual_height_jump thetaLevelThreshold; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : dual_height_jump g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact eq_zero_of_explicit_vanishing (admissible_of_dual_height_jump_le hM h4 hle) d F hF h

def levelBoundGrowth (g : ℕ) : ℕ := levelModulus2 g * (4 * dual_height_jump g * (4 * dual_height_jump (g + 1)))

def unipotentRelationsBound (g M : ℕ) : ℕ := finalGrowth (BoundedDifferenceChartEquations.cumulativeTowerBudget vanishingOrderSlopeBound) (g + M)

theorem bound_inequalities_and_computable (size : ∀ G G', IteratedLift 3 G G' → Size2.BoxEstimates G') (hn : Size2.NormalizationOfRelativeRelation) :
    ThetaConeWithBounds levelBoundGrowth unipotentRelationsBound unipotentRelationsBound (fun g M _ => 2 * unipotentRelationsBound g M) ∧
      Computable (finalGrowth (BoundedDifferenceChartEquations.cumulativeTowerBudget vanishingOrderSlopeBound)) :=
  (main_bound_computable_of_steps (jump_iterate_property size hn ArithmeticCore.HeightUnderFieldExtension.growth_amplification_computable) ArithmeticCore.HeightUnderFieldExtension.growth_amplification_computable modular_field_generated_holds bounded_growth_property_holds cotangent_realization_reduction growth_lift_of_bounded_presentation
    lift_pair_implication cech_vanishing_step_holds independent_sections_step regular_functions_input_holds bounded_growth_parameter_descent assembly_step_holds levelModulus2 _ _ levelConditions_of_dvd
    (BoundedDifferenceChartEquations.uniformRelationBounds_of_uniform uniform_fourier_determination_holds)).imp_right
      fun h => h BoundedDifferenceChartEquations.computable_cumulative_budget

theorem computable_levelBoundGrowth : Computable levelBoundGrowth :=
  Primrec.nat_mul.to_comp.comp levelModulus_computable (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) computable_dual_height_jump)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computable_dual_height_jump.comp Computable.succ)))

theorem main_bound_computable_holds (size : ∀ G G', IteratedLift 3 G G' → Size2.BoxEstimates G') (hn : Size2.NormalizationOfRelativeRelation) :
    ComputableThetaConeBounds := by
  obtain ⟨h, hc⟩ := bound_inequalities_and_computable size hn
  have hb : Computable₂ unipotentRelationsBound := hc.comp Primrec.nat_add.to_comp
  exact ⟨levelBoundGrowth, unipotentRelationsBound, unipotentRelationsBound, fun g M _ => 2 * unipotentRelationsBound g M, computable_levelBoundGrowth,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem admissible_level_multiple : FrameRealizabilityWithLevelBound levelModulus2 := fun g hg =>
  ⟨by unfold levelModulus2; omega, fun M hM hdvd =>
    (theta_realizations_of_level_bound g hg M hM
      ((by unfold levelModulus2; omega : dual_height_jump g ≤ levelModulus2 g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
