/- Reading edition
Proves finite dimensionality over the rational function field for a cubic model and
combines model and atlas hypotheses to establish the transfer implication.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace transfer_of_model_and_atlas
open Polynomial IntermediateField

theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : NormalizedWeierstrassModel D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let elemX : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * elemX + 1) * X - C (elemX ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F elemX = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem is_curve_function_field_of_good_reduction {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : NormalizedWeierstrassModel D α x y) : IsCurveFunctionField K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

end transfer_of_model_and_atlas

theorem transfer_of_model_and_atlas : ModelAndAtlasImpliesTransfer := by
  intro hElliptic hAuxInput exists_flow hGrowth hUpBounds hParamData p _ k L _ _ _ _ e f t y hp3 hsq hHomogMonic hDouble
  obtain ⟨F, hField, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, hIntertwines⟩ :=
    hAuxInput p k L e f t y hp3 hsq hHomogMonic hDouble
  refine ⟨F, hField, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, hIntertwines⟩
  have hAlphaCube : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have hFlow : RegularDerivationWithConstantKernel D := exists_flow p F D α x y' hD hAlphaCube
  have hC : IsCurveFunctionField (PadicAlgCl p) F := transfer_of_model_and_atlas.is_curve_function_field_of_good_reduction hD
  obtain ⟨l, hl⟩ := hElliptic p
  obtain ⟨A, hA⟩ : ∃ A : SquareStepRayCover l D, A.HasAdmissibleFactorizations := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact hGrowth p F D l α x y' hl hD h1 h2
    · exact hUpBounds p F D l α x y' hl hD h1
  exact ⟨hFlow, hC, hParamData p F D hp2 l A hA hFlow⟩

end ArithmeticCore.QuadrilateralBound
