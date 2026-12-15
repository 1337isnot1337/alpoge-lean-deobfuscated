/- Reading edition
Bounds the dimension jump between the first two steps of an integer-step filtration, plus
one, by the square of its norm from zero.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Auxiliary.A.AsymptoticVolumeOfMatrixFamilies

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.StepNormBound

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels MetricCone

theorem dim_step_one_sub_le_norm_sq {A : ArithmeticModel} {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    FiniteRankModel.size2 (z.step 1) + 1 - FiniteRankModel.size2 (z.step 0) ≤ norm2 z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have hValEq : ∀ S : A.M.Sub Unit, AuxiliaryTheory.val S = FiniteRankModel.size2 S := fun S => FiniteRankModel.val_eq_dim S
  have hDimOne : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := by
    rw [AuxiliaryTheory.mass2, hValEq, ConeMatrices.dim_top A Unit]
    simp
  have h1 : FiniteRankModel.size2 (z.step 1) = z.extendedGroupLaw.real (Set.Ici 1) := by
    rw [Filtration2.distribution_Ici, hValEq]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - FiniteRankModel.size2 (z.step 0) = z.extendedGroupLaw.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [Filtration2.distribution_Iio, hDimOne, hc (-1 + ε), hce, Int.cast_zero, hValEq]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.extendedGroupLaw := (Filtration2.memLp_two_id2 z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.extendedGroupLaw.real (Set.Ici 1) + (1 - ε) ^ 2 * z.extendedGroupLaw.real (Set.Iio (-1 + ε)) ≤ norm2 z ^ 2 := by
    intro ε hε hε'
    rw [Filtration2.norm_sq_eq_integral_sq]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.extendedGroupLaw :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.extendedGroupLaw :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - FiniteRankModel.size2 (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - FiniteRankModel.size2 (z.step 0) with hBDef
  by_contra hlt
  push Not at hlt
  set δ := z.extendedGroupLaw.real (Set.Ici 1) + B - norm2 z ^ 2 with hδ
  have hDeltaPos : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with hEpsDef
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hDeltaPos (by linarith))
  have hEpsLtOne : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hEpsBound : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← hEpsDef] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 hEpsLtOne
  rw [← h0 ε hε0 hEpsLtOne] at hk
  have hQuadLe : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end ZetaTheory.Probabilistic.NodeDegreeBounds.StepNormBound
