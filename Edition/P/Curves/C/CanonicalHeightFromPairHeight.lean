/- Reading edition
Combines Laurent expansion base change and marked height estimates to convert a
positive-genus pair height bound B into a canonical height bound B + 4d.
-/

import P.GeometricBounds.D.DifferentialHeightEstimatesAssembly
import P.Curves.S.SplittingViaLaurentExpansionLifts

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open MilnorWood2 Module StepBounds.LocalGermData

theorem main_assembly : PolarFormBoundOfMarkedHeight :=
  have pull := Approximation3.plane_model_from_cells Genus2.LaurentFiltrations.gradedFamily
  pointed_differential_steps.combinedEstimate Approximation3.place_comap_properties
    (pointed_differential_steps.pullEstimate pull Approximation3.nonarch_bounded_series_ring pointed_differential_steps.denominator2 pointed_differential_steps.clear)
    (pointed_differential_steps.convergenceEstimate pull Approximation3.convergent_laurent_algebra Approximation3.plane_model_injective_near_zero Approximation3.area_mean_value_inequalities pointed_differential_steps.clear)

theorem canonical_height_of_pair_height (hG : WeightedCopyFamily.BaseIngredients) (hE : LaurentExpansionBaseChange) : CanonicalHeightOfPairHeight := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.hSectionAux3 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.divisor_ideal_exists F P j hj
  have := StepBounds.Divisor2.finite_quotient_from_cells hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, hSpec, hk⟩ := exists_lift_with_split_evaluations hG hE σ hj hI
  have hGProp : Approximation3.IsGenusGapAlgebra g (regularOff2 j') := by
    rw [L.ring, ← hgen]
    exact (pointed_differential_steps.cellBound hG.cells Approximation3.place_comap_properties F E _ 0 _ Fin.elim0 hA.2).1
  have key := main_assembly E g n m _ χ _ hg hm hGProp (marked_height_le_of_divisor_height_le Approximation3.place_comap_properties L.ring hA.2.1 hk
    (h F P j I S hd hgen ((splitting_of_expansion_base_change hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.section_height_iff_polar_forms E σ.C σ.x j' n m σ.y χ _ L.above hm hSpec]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hFinrankMul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [hFinrankMul, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem canonical_height_of_section_reductions : SectionHeightReductions → WeightedCopyFamily.BaseIngredients → WeightedCopyFamily.WeightedCopySteps → CanonicalHeightOfPairHeight := fun s hG _ =>
  canonical_height_of_pair_height hG (s.xi2 hG.toArithmeticPrerequisites (s.nu5 hG.toArithmeticPrerequisites))

end ArithmeticCore.SmoothCurveData.MainAssembly
