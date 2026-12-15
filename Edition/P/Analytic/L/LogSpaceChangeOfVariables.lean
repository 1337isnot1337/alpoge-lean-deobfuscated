/- Reading edition
Builds an explicit invertible matrix relating shifted logarithmic coordinates to
coordinates indexed by infinite places, computes its determinant, and derives the
resulting Jacobian factor for integrals and lower integrals.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def diagonalScaleVector (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def multRatioVector (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def basePlaceIndicator (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def logCoordinateMatrix (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - basePlaceIndicator K u) *
      Matrix.replicateRow Unit (fun u ↦ basePlaceIndicator K u + multRatioVector K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -basePlaceIndicator K u) * Matrix.replicateRow Unit (multRatioVector K)) *
      Matrix.diagonal (diagonalScaleVector K))

private theorem rankOneUpdate_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem multRatio_dot_scaled (x : InfinitePlace K → ℝ) :
    multRatioVector K ⬝ᵥ (fun u ↦ diagonalScaleVector K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [multRatioVector, diagonalScaleVector, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem multRatio_dot_indicator : multRatioVector K ⬝ᵥ basePlaceIndicator K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [multRatioVector, basePlaceIndicator, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem indicator_dot_eq_apply (y : InfinitePlace K → ℝ) : basePlaceIndicator K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [basePlaceIndicator, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem logCoordinateMatrix_mulVec_apply (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (logCoordinateMatrix K *ᵥ x) v = x w₀ + logPlaceCoord (fun w ↦ x w.1) v := by
  have hDiagonalMulVecEq : Matrix.diagonal (diagonalScaleVector K) *ᵥ x = fun u ↦ diagonalScaleVector K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [logCoordinateMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDiagonalMulVecEq,
    rankOneUpdate_mulVec, rankOneUpdate_mulVec]
  have hb : (fun i ↦ diagonalScaleVector K i * x i + -basePlaceIndicator K i * (multRatioVector K ⬝ᵥ fun u ↦ diagonalScaleVector K u * x u)) =
      (fun u ↦ diagonalScaleVector K u * x u) + (-(multRatioVector K ⬝ᵥ fun u ↦ diagonalScaleVector K u * x u)) • basePlaceIndicator K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ basePlaceIndicator K u + multRatioVector K u) = basePlaceIndicator K + multRatioVector K := rfl
  rw [hb, hd, add_dotProduct, indicator_dot_eq_apply, dotProduct_add, dotProduct_smul, multRatio_dot_indicator, multRatio_dot_scaled x]
  by_cases hWitness : v = w₀
  · subst hWitness
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basePlaceIndicator, diagonalScaleVector, logPlaceCoord, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basePlaceIndicator, diagonalScaleVector, logPlaceCoord, hWitness, ↓reduceIte,
      ↓reduceDIte]
    ring


private theorem det_logCoordinateMatrix : (logCoordinateMatrix K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ basePlaceIndicator K u + multRatioVector K u) ⬝ᵥ (fun u ↦ 1 - basePlaceIndicator K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [basePlaceIndicator, multRatioVector, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : multRatioVector K ⬝ᵥ (fun u ↦ -basePlaceIndicator K u) = 0 := by
    rw [show (fun u ↦ -basePlaceIndicator K u) = -basePlaceIndicator K from rfl, dotProduct_neg, multRatio_dot_indicator, neg_zero]
  have h3 : ∏ v, diagonalScaleVector K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, diagonalScaleVector K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [diagonalScaleVector, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [diagonalScaleVector, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [logCoordinateMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem det_logCoordinateMatrix_pos : 0 < (logCoordinateMatrix K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [det_logCoordinateMatrix]
  positivity

private noncomputable def splitBasePlaceEquiv (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem measurePreserving_splitBasePlaceEquiv : MeasurePreserving (splitBasePlaceEquiv K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem splitBasePlaceEquiv_apply_base (p : ℝ × logSpace K) : splitBasePlaceEquiv K p w₀ = p.1 := by
  simp [splitBasePlaceEquiv]
  rfl

private theorem splitBasePlaceEquiv_restrict (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ splitBasePlaceEquiv K p w.1) = p.2 := by
  funext w
  simp [splitBasePlaceEquiv, w.2]
  rfl

private noncomputable def logCoordinateLinearMap (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (logCoordinateMatrix K)

private theorem det_logCoordinateLinearMap_ne_zero : LinearMap.det (logCoordinateLinearMap K) ≠ 0 := by
  rw [logCoordinateLinearMap, LinearMap.det_toLin']
  exact det_logCoordinateMatrix_pos.ne'

private noncomputable def logCoordinateMeasurableEquiv (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((logCoordinateLinearMap K).equivOfDetNeZero det_logCoordinateLinearMap_ne_zero).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem logCoordinateMeasurableEquiv_apply (x : InfinitePlace K → ℝ) : logCoordinateMeasurableEquiv K x = logCoordinateMatrix K *ᵥ x := rfl

private theorem add_logEmbedding_eq_mixedLog (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + logPlaceCoord p.2 v) = logCoordinateMeasurableEquiv K (splitBasePlaceEquiv K p) := by
  funext v
  rw [logCoordinateMeasurableEquiv_apply, logCoordinateMatrix_mulVec_apply, splitBasePlaceEquiv_apply_base, splitBasePlaceEquiv_restrict]

private theorem map_logCoordinateEquiv_volume : Measure.map (logCoordinateMeasurableEquiv K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (det_logCoordinateLinearMap_ne_zero (K := K))
  have hpos := det_logCoordinateMatrix_pos (K := K)
  rw [show ⇑(logCoordinateMeasurableEquiv K) = ⇑(logCoordinateLinearMap K) from rfl, this, logCoordinateLinearMap, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), det_logCoordinateMatrix, inv_div]

theorem integral_shifted_logCoord_eq (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + logPlaceCoord p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logPlaceCoord p.2 v)) =
      fun p ↦ h (logCoordinateMeasurableEquiv K (splitBasePlaceEquiv K p)) := funext fun p ↦ by rw [add_logEmbedding_eq_mixedLog]
  rw [hf, measurePreserving_splitBasePlaceEquiv.integral_comp' (fun x ↦ h (logCoordinateMeasurableEquiv K x)),
    ← integral_map_equiv (logCoordinateMeasurableEquiv K) h, map_logCoordinateEquiv_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem integrable_shifted_logCoord_iff (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logPlaceCoord p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logPlaceCoord p.2 v)) =
      (h ∘ logCoordinateMeasurableEquiv K) ∘ splitBasePlaceEquiv K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, add_logEmbedding_eq_mixedLog]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, measurePreserving_splitBasePlaceEquiv.integrable_comp_emb (splitBasePlaceEquiv K).measurableEmbedding,
    ← integrable_map_equiv (logCoordinateMeasurableEquiv K) h, map_logCoordinateEquiv_volume, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

theorem lintegral_shifted_logCoord_eq (h : (InfinitePlace K → ℝ) → ENNReal) (hh : Measurable h) :
    ∫⁻ p : ℝ × logSpace K, h (fun v ↦ p.1 + logPlaceCoord p.2 v) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) * ∫⁻ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logPlaceCoord p.2 v)) =
      fun p ↦ h (logCoordinateMeasurableEquiv K (splitBasePlaceEquiv K p)) := funext fun p ↦ by rw [add_logEmbedding_eq_mixedLog]
  rw [hf, measurePreserving_splitBasePlaceEquiv.lintegral_comp_emb (splitBasePlaceEquiv K).measurableEmbedding
      (fun x ↦ h (logCoordinateMeasurableEquiv K x)),
    ← lintegral_map_equiv h (logCoordinateMeasurableEquiv K), map_logCoordinateEquiv_volume, lintegral_smul_measure, smul_eq_mul]

end HeckeAnalysis

end Deduction2
