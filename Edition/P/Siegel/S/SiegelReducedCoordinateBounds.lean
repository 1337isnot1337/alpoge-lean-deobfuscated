/- Reading edition
Shows every point of the Siegel domain can be moved by the symplectic subgroup to a
reduced point, and reduced points satisfy explicit lattice coordinate bounds.
-/

import P.Siegel.S.SiegelThetaLevelConstants
import P.AdditionalResults.I.IntegralTriangularReduction
import P.AdditionalResults.E.ExplicitSymplecticTransformations
import P.AbelianHeights.T.ThetaProductsFramesAndAuxiliaryBounds
import P.AbelianHeights.S.SymplecticActionOnSiegelSpace
import P.Arithmetic.R.ReducedQuadraticFormComparisonBounds

set_option autoImplicit false

noncomputable section
namespace Siegel2.N
open ArithmeticCore.AbelianHeights2 Matrix Complex

variable {g : ℕ}

theorem unitriangular_conj_diag_apply_first {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem exists_translation (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : CoordinateFamily g, symplecticAction2 γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [symplecticAction2, symplecticNumerator, symplecticDenominator]

theorem exists_reduced_translate (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) : ∃ γ : SubFamily g, isSiegelReduced (act2 γ.1 τ) := by
  have hA := symplectic_action_well_defined g
  obtain ⟨γ₀, m₀, hmax⟩ := max_imDet_attained g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, hFirstCond, hSum8, hStep53, hFixed53, hDegreeBound25, hTriangular3⟩ := PolynomialHeightBounds.levelReduction2.integral_triangular_reduction g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := PolynomialHeightBounds.levelReduction2.exists_symplectic_congruence g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := exists_translation (Matrix.of fun i j => -round (symplecticAction2 (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (symplecticAction2 (γ₂ * (γ₁ * γ₀)) τ).map im = PolynomialHeightBounds.levelReduction2.congr U ((symplecticAction2 γ₀ τ).map im) := by
    have f₁ : symplecticAction2 (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [PolynomialHeightBounds.levelReduction2.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(symplecticAction2 (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, hFirstCond, hSum8, hStep53, hFixed53, hDegreeBound25, fun i hi => ?_, i₂.trans hTriangular3⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := PolynomialHeightBounds.levelReduction2.exists_symplectic_partial_inversion g
  have h1 := det_im_symplecticMobius_mul_normSq m₃ s₂
  rw [show (automorphyFactor3 γ₃ (symplecticAction2 (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((symplecticAction2 (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((symplecticAction2 γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, PolynomialHeightBounds.levelReduction2.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (symplecticAction2 (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (unitriangular_conj_diag_apply_first d hFirstCond hSum8 rfl).symm.trans (congrFun (congrFun (i₂.trans hTriangular3) 0) 0).symm
  have hAbsBounds := abs_le.1 (r₂ 0 0)
  have h7 := hFixed53 0
  rw [← h3] at h2
  change ((symplecticMobius γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (symplecticAction2 (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 hAbsBounds
  have hOneLeNorm : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem reduced_coordinate_bound {τ : CoordinateFamily g} (h : isSiegelReduced τ) : IsReduced3 (1 / reduce2 g) τ := by
  obtain ⟨hs, hr, ν, d, hFirstCond, hSum8, hStep53, hFixed53, hDegreeBound25, hAuxBound2, hTriangular3⟩ := h
  obtain ⟨scaledNOneLe, hScaledAux, firstIndexCard⟩ := ArithmeticCore.HeightUnderFieldExtension.IsTriangularReduced.explicit_comparison_bounds ⟨ν, d, hFirstCond, hSum8, hStep53, hFixed53, hDegreeBound25, hTriangular3⟩
  have e : 1 / (reduce2 g : ℝ) = 1 / (ArithmeticCore.HeightUnderFieldExtension.reductionBound2 g : ℝ) / 2 := by
    rw [show reduce2 g = 2 * ArithmeticCore.HeightUnderFieldExtension.reductionBound2 g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (ArithmeticCore.HeightUnderFieldExtension.reductionBound2 g : ℝ) := by positivity
  rw [e]
  generalize 1 / (ArithmeticCore.HeightUnderFieldExtension.reductionBound2 g : ℝ) = c at scaledNOneLe hScaledAux firstIndexCard hp
  simp only [Matrix.map_apply] at scaledNOneLe hScaledAux firstIndexCard
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun hTriangular3 _) _).trans (unitriangular_conj_diag_apply_first d hFirstCond hSum8 rfl)
    have := hScaledAux ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [hAuxBound2 ⟨0, i.pos⟩ rfl]
  · nlinarith [firstIndexCard i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [scaledNOneLe m, mul_nonneg hp h0]

theorem siegel_reduction_bounds : SiegelReductionBound2 := fun _ => ⟨exists_reduced_translate, fun _ => reduced_coordinate_bound⟩

end Siegel2.N
