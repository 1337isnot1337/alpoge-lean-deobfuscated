/- Reading edition
Shows Gaussian quadrant probabilities depend only on Gram-type quantities, computes second
moments of the Gaussian pair, and recovers norms and Gram pairings of filtrations whose
joint steps match quadrant probabilities.
-/

module

public import P.Auxiliary.Q.QuadrantLimitsAndGaussianDifferences
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory
open MetricCone

theorem gaussianQuadrant_congr_cov {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    gaussianQuadrant p q r a b = gaussianQuadrant p' q' r' a b := by
  rw [← gaussianPair_quadrant, ← gaussianPair_quadrant, measure_eq_of_bivariate_mgf_eq_pos (gaussian_pair_has_all_exp_moments p q r)
    (gaussian_pair_has_all_exp_moments p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [bivariate_mgf_gaussian_pair, bivariate_mgf_gaussian_pair, e]

theorem integral_fst_sq_bivariateGaussian (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂gaussianPair p q r = p ^ 2 := by
  have h := integral_gaussianPair p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_sq_sub_gaussianPair] at h
  simpa [integral_gaussianPair p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem integral_snd_sq_bivariateGaussian (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂gaussianPair p q r = q ^ 2 + r ^ 2 := by
  have h := integral_gaussianPair 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_sq_sub_gaussianPair] at h
  simpa [integral_gaussianPair p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem Filtration2.norm_gram_of_gaussianQuadrant {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianQuadrant p q r a b) :
    norm2 x ^ 2 = p ^ 2 ∧ pairing2 x y = p * q ∧ norm2 y ^ 2 = q ^ 2 + r ^ 2 := by
  have hPairwiseComparison := jointMeasure_unique x y fun a b => (gaussianPair_quadrant p q r a b).trans (h a b).symm
  have hx : norm2 x ^ 2 = p ^ 2 := by
    rw [norm_sq_eq_integral_sq, ← map_fst_jointMeasure x y, integral_map (by fun_prop) (by fun_prop), hPairwiseComparison,
      integral_fst_sq_bivariateGaussian]
  have hy : norm2 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [norm_sq_eq_integral_sq, ← map_snd_jointMeasure x y, integral_map (by fun_prop) (by fun_prop), hPairwiseComparison,
      integral_snd_sq_bivariateGaussian]
  refine ⟨hx, ?_, hy⟩
  rw [MetricCone.pairing2, hx, hy, dist_sq_eq_integral_shiftOverlap, hPairwiseComparison, integral_sq_sub_gaussianPair]
  ring

end AuxiliaryTheory
