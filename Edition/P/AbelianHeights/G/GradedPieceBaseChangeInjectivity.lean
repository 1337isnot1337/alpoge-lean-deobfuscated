/- Reading edition
Evaluates homogeneous components into graded pieces after base change, shows relation
ideal elements evaluate to zero and every element has a homogeneous preimage, and deduces
injectivity of base-changed graded maps.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps
import P.AbelianHeights.L.LaurentChartsAndGradedCechGluing

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.AbelianHeights2 TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def homogeneousEvalToPiece (y : ι → K) (m : ℕ) : MvPolynomial ι B →ₗ[B] gradedPiece B y m :=
  LinearMap.codRestrict _ ((aeval y).toLinearMap ∘ₗ homogeneousComponent m) fun G =>
    mem_graded_piece_iff_homogeneous.2 ⟨_, homogeneousComponent_isHomogeneous m G, rfl⟩

variable (B) (T : Type) [CommRing T] [Algebra B T]

private def baseChangedGradedEvaluation (y : ι → K) (m : ℕ) : MvPolynomial ι T →ₗ[T] T ⊗[B] gradedPiece B y m :=
  (homogeneousEvalToPiece y m).baseChange T ∘ₗ (algebraTensorAlgEquiv B T).symm.toLinearMap

variable {B T}

private theorem base_changed_graded_evaluation_map (y : ι → K) (m : ℕ) (H : MvPolynomial ι B) :
    baseChangedGradedEvaluation B T y m (map (algebraMap B T) H) = 1 ⊗ₜ homogeneousEvalToPiece y m H := by
  simp [baseChangedGradedEvaluation, algebraTensorAlgEquiv_symm_map]

private theorem homogeneousEval_eq_zero_of_mem {y : ι → K} (hg : HasHomogeneousRelations B y) (m : ℕ)
    {G : MvPolynomial ι T} (hG : G ∈ baseChangeRelationIdeal B T y) : baseChangedGradedEvaluation B T y m G = 0 := by
  suffices ∀ P, baseChangedGradedEvaluation B T y m (P * G) = 0 by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d t =>
      have h0 : homogeneousEvalToPiece y m (monomial d 1 * H) = 0 :=
        Subtype.ext (hg _ (by rw [map_mul, RingHom.mem_ker.1 hH, mul_zero]) m)
      rw [show monomial d t * map (algebraMap B T) H =
          t • map (algebraMap B T) (monomial d 1 * H) by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one],
        map_smul, base_changed_graded_evaluation_map, h0, tmul_zero, smul_zero]
    | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]
  | zero => simp
  | add x z _ _ hx hz => exact fun P => by rw [mul_add, map_add, hx, hz, add_zero]
  | smul a x _ hx => exact fun P => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem exists_homogeneous_preimage (y : ι → K) (m : ℕ) (z : T ⊗[B] gradedPiece B y m) :
    ∃ G : MvPolynomial ι T, G.IsHomogeneous m ∧ baseChangedGradedEvaluation B T y m G = z := by
  induction z using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨H, hH, hs⟩ := mem_graded_piece_iff_homogeneous.1 s.2
    refine ⟨t • map (algebraMap B T) H, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      exact (hH.map _).C_mul t
    · rw [map_smul, base_changed_graded_evaluation_map, smul_tmul', smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by simp [homogeneousEvalToPiece, homogeneousComponent_eq_self hH, hs])
  | add z w hz hw =>
    obtain ⟨G, hG, rfl⟩ := hz
    obtain ⟨H, hH, rfl⟩ := hw
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩

private theorem gradedToTorus_homogeneousEval {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ)
    (G : MvPolynomial ι T) : (gradedPieceToTorus B y o m).baseChange T (baseChangedGradedEvaluation B T y m G) =
      aeval (fun a => (baseChangeRatioUnit B T hy o a : T ⊗[B] ratioAlgebra B y))
        (homogeneousComponent m G) := by
  obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv (σ := ι) B T).surjective G
  induction x using TensorProduct.inductionOn with
  | tmul t H =>
    have hc : homogeneousComponent m (map (algebraMap B T) H) =
        map (algebraMap B T) (homogeneousComponent m H) := by
      ext d
      simp only [coeff_homogeneousComponent, coeff_map]
      split_ifs <;> simp
    have hAeval : aeval (R := B) (fun a => (coordRatioUnit B hy o a : ratioAlgebra B y))
        (homogeneousComponent m H) = gradedPieceToTorus B y o m (homogeneousEvalToPiece y m H) := by
      refine Subtype.ext ?_
      have h := comp_aeval_apply (R := B) (f := fun a => (coordRatioUnit B hy o a : ratioAlgebra B y))
        (ratioAlgebra B y).val (homogeneousComponent m H)
      simp only [Subalgebra.coe_val] at h
      rw [h]
      simp only [gradedPieceToTorus, homogeneousEvalToPiece, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, coordRatioUnit, div_eq_inv_mul (y _)]
      rw [aeval_mul_of_is_homogeneous7 (homogeneousComponent_isHomogeneous m H), inv_pow,
        inv_mul_eq_div]
    rw [algebraTensorAlgEquiv_tmul]
    simp only [map_smul]
    rw [hc, base_changed_graded_evaluation_map, aeval_map_algebraMap, LinearMap.baseChange_tmul, ← hAeval,
      ← Algebra.TensorProduct.includeRight_apply, comp_aeval_apply]
    rfl
  | add x w hx hw => simp only [map_add, hx, hw]

theorem gradedPieceInjectivity_holds : gradedPieceInjectivity := by
  intro B K ι T _ _ _ _ _ y hy o m hg hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨G, hGMem, rfl⟩ := exists_homogeneous_preimage y m z
  refine homogeneousEval_eq_zero_of_mem hg m (hG G hGMem ?_)
  rwa [gradedToTorus_homogeneousEval hy, homogeneousComponent_eq_self hGMem] at hz

end ArithmeticCore.AbelianHeights2.LogChartPatching
