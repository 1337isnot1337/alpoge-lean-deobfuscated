/- Reading edition
Combines two exceptional factor estimates using subadditivity of logarithmic house and
verifies the reduction property for homogeneous monic forms to obtain the combined height
bound.
-/

import P.NumberFields.E.ExplicitIrreducibleReductionBound
import P.NumberFields.R.ResultantDegreeTwentyFourBound

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

private theorem log_house_mul_le13 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  unfold logHouse
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem coord_dual_of_reduce_monic_form {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* ResidueClosureWittVectors p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : HomogeneousMonicForm a N G) :
    WeightedMonicForm a N (reduceForm σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [reduceForm, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [reduceForm, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map wittConstCoeff

theorem assemble_nondegenerate_reduction : nondegenerateReductionAssembly := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, hEBound, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, hEBound2, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero hEBound hEBound2, ?_, fun p _ σ hu hp => ?_⟩
  · have := log_house_mul_le13 E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, coord_dual_of_reduce_monic_form σ hD.form, (hD.data.lambdaHomogeneous.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem nondegenerate_reduction_bound : nondegenerateReductionBound combinedHeightConstant :=
  assemble_nondegenerate_reduction _ _ irreducible_reduction_bound common_divisor_degree_bound

end ArithmeticCore.NumberFields
