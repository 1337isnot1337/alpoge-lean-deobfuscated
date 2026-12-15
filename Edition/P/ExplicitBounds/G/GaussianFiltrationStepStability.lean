/- Reading edition
Bounds Gaussian tail variation using interval measures and derives step distance estimates
for filtrations close to a Gaussian filtration, including after reduction.
-/

import P.ExplicitBounds.L.LatticeReductionEstimateStatements
import P.Auxiliary.F.FiltrationJointMeasureMarginals
import P.Auxiliary.G.GaussianPairContinuityAndCovariance
import P.Auxiliary.V.ValuedModularLatticesAndCompleteness

open scoped NNReal

noncomputable section

namespace ArithBounds.LatticeReductionBounds
open AuxiliaryTheory ValuedLattice

open MeasureTheory ProbabilityTheory Set

private theorem standard_gaussian_Ico_le (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem gaussian_tail_diff_le_of_le {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |scaledGaussianTail d b - scaledGaussianTail d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hMulPreimageIci : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hDivLeDiv : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici hDivLeDiv]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : scaledGaussianTail d b - scaledGaussianTail d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [scaledGaussianTail, hMulPreimageIci, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 hDivLeDiv)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (standard_gaussian_Ico_le _ _)).trans (le_of_eq ?_)
  field_simp

theorem gaussian_tail_lipschitz : GaussianTailLipschitz := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_tail_diff_le_of_le hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_tail_diff_le_of_le hd h

theorem gaussian_step_value : GaussianStepValue := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← Filtration2.distribution_Ici, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    scaledGaussianTail]
  rfl

theorem gaussian_step_distance_bound : GaussianStepDistanceBound := by
  intro L _ x w v e r b hWitness hr law hd
  have hSqrtVPos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hWitness)
  have hLawEstimate := gaussian_step_value L w v hWitness law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  have hStepRelLe : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), hLawEstimate, hLawEstimate, e1]
    have h := gaussian_tail_lipschitz (Real.sqrt v) (a - r) a hSqrtVPos
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have hDistStepBound : ∀ (p q : Filtration2 L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := Filtration2.sq_mul_rel_le_dist_sq p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (rel_triangle _ (w.step (b - r)) _).trans (add_le_add (hDistStepBound x w b hd) (hStepRelLe b))
  have t := rel_triangle (w.step b) (w.step (b + r)) (x.step b)
  have c2 := hDistStepBound w x (b + r) (by rwa [dist_comm])
  have g2 := hStepRelLe (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [valDist_eq_rel_add_rel, mul_div_assoc]
  linarith

theorem reduced_gaussian_step_distance_bound : ReducedGaussianStepDistanceBound :=
  fun A P y w v e r b hWitness hr law hd =>
    gaussian_step_distance_bound _ (A.restrictValue P y) w v e r b hWitness hr law hd

end ArithBounds.LatticeReductionBounds
