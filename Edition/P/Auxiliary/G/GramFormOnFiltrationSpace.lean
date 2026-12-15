/- Reading edition
Expresses the Gram pairing of filtrations as integrals against a joint coupling measure,
deriving the squared-distance formula, scaling and sum identities, and the midpoint
property establishing a CAT(0) structure.
-/

module

public import P.Auxiliary.F.FiltrationMetricCompletenessPart2
public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2.FiltrationCalculus
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_mul_comp (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem inner_self_eq_integral_sq (x : Filtration2 L) : gram2 x x = ∫ a, a ^ 2 ∂x.extendedGroupLaw := by
  rw [gram2, jointMeasure_self, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem inner_self_eq_integral_fst_sq (x y : Filtration2 L) : gram2 x x = ∫ p, p.1 ^ 2 ∂jointMeasure x y := by
  rw [inner_self_eq_integral_sq, ← map_fst_jointMeasure x y, integral_map (by fun_prop) (by fun_prop)]

theorem inner_self_eq_integral_snd_sq (x y : Filtration2 L) : gram2 y y = ∫ p, p.2 ^ 2 ∂jointMeasure x y := by
  rw [inner_self_eq_integral_sq, ← map_snd_jointMeasure x y, integral_map (by fun_prop) (by fun_prop)]

theorem integral_quadratic_eq_inner (x y : Filtration2 L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointMeasure x y =
      α * gram2 x x + β * gram2 y y + γ * gram2 x y := by
  have h1 := ((memLp_fst_jointMeasure x y).integrable_sq).const_mul α
  have h2 := ((memLp_snd_jointMeasure x y).integrable_sq).const_mul β
  rw [integral_add (h1.fun_add h2) ((integrable_mul_comp x y).const_mul γ), integral_add h1 h2]
  simp only [integral_const_mul, ← inner_self_eq_integral_fst_sq x y, ← inner_self_eq_integral_snd_sq x y]
  rfl

private theorem integral_quadratic_eq_gram {x y : Filtration2 L} {f : ℝ × ℝ → ℝ} (α β γ : ℝ)
    (h : ∀ p : ℝ × ℝ, f p = α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) :
    ∫ p, f p ∂jointMeasure x y = α * gram2 x x + β * gram2 y y + γ * gram2 x y := by
  simp_rw [h, integral_quadratic_eq_inner]

theorem dist_sq_eq_inner (x y : Filtration2 L) : dist x y ^ 2 = gram2 x x + gram2 y y - 2 * gram2 x y := by
  rw [dist_sq_eq_integral_shiftOverlap, integral_quadratic_eq_gram 1 1 (-2) fun _ => by ring]
  ring

theorem inner_scale_scale (s t : ℝ≥0) (x y : Filtration2 L) : gram2 (scale_transfer_props s x) (scale_transfer_props t y) = s * t * gram2 x y := by
  rw [gram2, jointMeasure_scale, integral_map (by fun_prop) (by fun_prop),
    integral_quadratic_eq_gram 0 0 (s * t) fun _ => by ring]
  ring

theorem scale_one (x : Filtration2 L) : scale_transfer_props 1 x = x :=
  ext_of_dense dense_univ fun a _ => by simp [step_scale_of_ne_zero one_ne_zero]

theorem scale_zero (x : Filtration2 L) : scale_transfer_props 0 x = const 0 :=
  ext_of_dense dense_univ fun a _ => by simp [transformed_filtration_eq]

theorem inner_scale_right (t : ℝ≥0) (x y : Filtration2 L) : gram2 x (scale_transfer_props t y) = t * gram2 x y := by
  simpa [scale_one] using inner_scale_scale 1 t x y

theorem inner_const_zero_right (x : Filtration2 L) : gram2 x (const 0) = 0 := by
  simpa [scale_zero] using inner_scale_right 0 x x

theorem dist_const_zero_sq (x : Filtration2 L) : dist x (const 0) ^ 2 = gram2 x x := by
  simp [dist_sq_eq_inner, inner_const_zero_right]

theorem inner_sum_self (x y : Filtration2 L) :
    gram2 (sum2 x y) (sum2 x y) = gram2 x x + gram2 y y + 2 * gram2 x y := by
  rw [inner_self_eq_integral_sq, measure_sum, integral_map (by fun_prop) (by fun_prop),
    integral_quadratic_eq_gram 1 1 2 fun _ => by ring]
  ring

theorem inner_self_sum (x y : Filtration2 L) : gram2 x (sum2 x y) = gram2 x x + gram2 x y := by
  rw [gram2, jointMeasure_sum_right, integral_map (by fun_prop) (by fun_prop),
    integral_quadratic_eq_gram 1 0 1 fun _ => by ring]
  ring

theorem filtration_box_structure : CompleteCATZeroSpace (Filtration2 L) := by
  have : CompleteSpace (Filtration2 L) := importedComplete
  refine CompleteCATZeroSpace.of_dense_midpoint_inequality dense_finite_step_range fun x hx y hy =>
    ⟨scale_transfer_props (1 / 2) (sum2 x y), fun z _ => ?_⟩
  have := gram_add_le_gram_sum z hx hy
  simp only [dist_sq_eq_inner]
  rw [inner_scale_scale, inner_scale_right, inner_sum_self]
  push_cast
  linarith

theorem scale_mul (s t : ℝ≥0) (x : Filtration2 L) : scale_transfer_props (s * t) x = scale_transfer_props s (scale_transfer_props t x) := by
  refine ext_of_dense dense_univ fun a _ => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · simp [transformed_filtration_eq]
  have := not_le.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs))
  by_cases ht : t = 0 <;> simp [transformed_filtration_eq, hs, ht, this, step_const, div_div, div_nonpos_iff]

theorem dist_scale_scale (t : ℝ≥0) (x y : Filtration2 L) : dist (scale_transfer_props t x) (scale_transfer_props t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_eq_inner, dist_sq_eq_inner, inner_scale_scale, inner_scale_scale, inner_scale_scale]
  ring

theorem dist_scale_same_point (s t : ℝ≥0) (x : Filtration2 L) :
    dist (scale_transfer_props s x) (scale_transfer_props t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    sq_abs, dist_const_zero_sq, dist_sq_eq_inner, inner_scale_scale, inner_scale_scale, inner_scale_scale]
  ring

theorem dist_left_half_sum (x y : Filtration2 L) : dist x (scale_transfer_props (1 / 2) (sum2 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_eq_inner, dist_sq_eq_inner, inner_scale_scale, inner_scale_right, inner_sum_self, inner_self_sum]
  push_cast
  ring

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
