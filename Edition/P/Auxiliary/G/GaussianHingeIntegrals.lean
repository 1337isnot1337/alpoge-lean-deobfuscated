/- Reading edition
Studies hinge integrals of scaled standard Gaussians, proving a tail integral identity,
identifying a filtration law as a scaled Gaussian from matching hinge integrals, and
computing tail and atom masses.
-/

module
public import P.Auxiliary.N.NormalizedStepDimensionIntegral
import P.Auxiliary.P.PositivePartIntegralsDetermineMeasures
import P.Auxiliary.G.GaussianHingeBounds

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.GaussianLimits
open MetricCone

private theorem integrable_const_mul_gaussian2 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem integral_neg_pos_part_eq_hinge (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussianHinge d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [gaussianHinge, gaussianReal_map_neg]

theorem integral_hinge_eq_sq (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussianHinge d ϑ + gaussianHinge d ϑ) = d ^ 2 := by
  have cut := MeasureFacts.integrable_cutoff (integrable_const_mul_gaussian2 d)
  have one : IntegrableOn (gaussianHinge d) (Ioi 0) := integrableOn_of_le_gaussianHinge
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (gaussianHinge_nonneg d) fun _ => le_rfl
  have key := MeasureFacts.integral_sq_eq_twice_pos_parts (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (integrable_const_mul_gaussian2 d) (by simp only [integral_neg_pos_part_eq_hinge]; exact one.add one)
  have hGaussianSecondMoment : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [integral_neg_pos_part_eq_hinge, mul_pow, integral_const_mul, hGaussianSecondMoment, mul_one] at key
  exact key.2.symm

variable {L : Type*} [CompleteValuedLattice L]

theorem integral_joint_eq_pos_part (y : Filtration2 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Filtration2.jointMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.extendedGroupLaw := by
  have e : Filtration2.jointMeasure y 0 = y.extendedGroupLaw.map fun a => (a, 0) := Filtration2.jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), Filtration2.zero_step]
    split_ifs with hb <;> simp [hb, ← Filtration2.distribution_Ici, CompleteValuedLattice.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem eq_gaussian_of_hinge {y : Filtration2 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.extendedGroupLaw = gaussianHinge d ϑ) :
    y.extendedGroupLaw = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.extendedGroupLaw := Filtration2.map_fst_jointMeasure y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (Filtration2.integrable_fst y y)
  refine MeasureFacts.measure_eq_of_positivePart_integrals_eq int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_const_mul_gaussian2 d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianHinge]

theorem gaussian_map_Ici_eq (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = scaledGaussianTail d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussian_map_singleton_eq_zero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem eq_smul_of_norm_dist {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {x y : X} {ξ : ℝ≥0}
    (hn : norm2 y = ξ * norm2 x) (hd : dist y x = |(ξ : ℝ) - 1| * norm2 x) : y = ξ • x := by
  have h := inner_smul_right2 ξ y x
  simp only [pairing2, normOf_smul, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end AuxiliaryTheory.GaussianLimits
