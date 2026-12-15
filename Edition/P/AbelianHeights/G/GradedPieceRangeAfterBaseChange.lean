/- Reading edition
Describes the range of a base-changed graded piece inside the torus algebra as evaluations
of homogeneous polynomials at coordinate ratio units, with chart membership after
multiplying by unit powers.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps
public import P.AbelianHeights.L.LaurentChartsAndGradedCechGluing

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
  {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι)

private theorem aeval_homogeneous_baseChangeRatio {m : ℕ} {G : MvPolynomial ι B} (hG : G.IsHomogeneous m) :
    aeval (fun a => (baseChangeRatioUnit B T hy o a : T ⊗[B] ratioAlgebra B y)) (map (algebraMap B T) G) =
      1 ⊗ₜ gradedPieceToTorus B y o m ⟨aeval y G, mem_graded_piece_iff_homogeneous.2 ⟨G, hG, rfl⟩⟩ := by
  rw [aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (R := B) (A := T)]
  refine ((comp_aeval_apply (f := fun a => (coordRatioUnit B hy o a : ratioAlgebra B y)) _ G).symm.trans ?_)
  congr 1
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, comp_aeval_apply]
  change aeval (fun a => y a / y o) G = aeval y G / y o ^ m
  simp_rw [div_eq_inv_mul, aeval_mul_of_is_homogeneous7 hG, inv_pow]

private theorem mem_base_change_range_iff_homogeneous_aeval (m : ℕ) (z : T ⊗[B] ratioAlgebra B y) :
    z ∈ LinearMap.range ((gradedPieceToTorus B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (baseChangeRatioUnit B T hy o a : T ⊗[B] ratioAlgebra B y)) G = z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul t s =>
      obtain ⟨_, hs⟩ := s
      obtain ⟨G, hG, rfl⟩ := mem_graded_piece_iff_homogeneous.1 hs
      refine ⟨C t * map (algebraMap B T) G, (hG.map _).C_mul t, ?_⟩
      rw [map_mul, aeval_C, aeval_homogeneous_baseChangeRatio hy o hG, LinearMap.baseChange_tmul,
        ← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      obtain ⟨G, hG, hGEq⟩ := hw
      obtain ⟨G', hG', hGPrimeEq⟩ := hw'
      exact ⟨G + G', hG.add hG', by rw [map_add, hGEq, hGPrimeEq, map_add]⟩
  · rintro ⟨G, hG, rfl⟩
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hm : (monomial d (1 : B)).IsHomogeneous m := isHomogeneous_monomial 1 <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    rw [← mul_one (G.coeff d), ← C_mul_monomial, map_mul, aeval_C, ← map_one (algebraMap B T),
      ← map_monomial, aeval_homogeneous_baseChangeRatio hy o hm, ← Algebra.smul_def, smul_tmul', smul_eq_mul,
      mul_one, ← LinearMap.baseChange_tmul]
    exact LinearMap.mem_range_self _ _

theorem gradedPieceRangeDescription_holds : gradedPieceRangeDescription := by
  intro B K ι T _ _ _ _ _ y hy o m z
  refine ⟨mem_base_change_range_iff_homogeneous_aeval hy o m z, fun hz c => ?_⟩
  obtain ⟨G, hG, rfl⟩ := (mem_base_change_range_iff_homogeneous_aeval hy o m z).1 hz
  rw [← aeval_mul_of_is_homogeneous7 hG, chartRing2, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, by simp [mul_comm]⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
