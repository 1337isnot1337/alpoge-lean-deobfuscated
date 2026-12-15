/- Reading edition
Develops basic metric cone facts, including nonnegativity and homogeneity of the norm from
zero, symmetry and scaling of the gram pairing, geodesic interpolation under scaling, and
concavity of gram pairings along geodesics.
-/

module

public import P.Auxiliary.C.ConeMetricSpacesAndBoxSumsPart2
public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone.MetricCone2
open CompleteCATZeroSpace

section Metric
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem smul_zero2 (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa [MetricCone.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem normOf_nonneg (x : X) : 0 ≤ norm2 x := dist_nonneg

theorem normOf_zero : norm2 (0 : X) = 0 := dist_self _

theorem normOf_smul (a : ℝ≥0) (x : X) : norm2 (a • x) = a * norm2 x := by
  simpa only [MetricCone.norm2, AuxiliaryTheory.MetricCone.MetricCone2.smul_zero2] using MetricCone.dist_smul_smul2 a x (0 : X)

theorem inner_comm (x y : X) : pairing2 x y = pairing2 y x := by
  simp [MetricCone.pairing2, dist_comm, add_comm]

theorem inner_self (x : X) : pairing2 x x = norm2 x ^ 2 := by
  simp [MetricCone.pairing2]

theorem inner_zero_right2 (x : X) : pairing2 x 0 = 0 := by
  simp [MetricCone.pairing2, MetricCone.norm2]

theorem gram_zero_left4 (x : X) : pairing2 0 x = 0 := by
  rw [inner_comm, inner_zero_right2]

theorem dist_sq_eq_norm_sq_sub_inner (x y : X) : dist x y ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 - 2 * pairing2 x y := by
  unfold MetricCone.pairing2
  ring

theorem eq_of_norm_le_and_sq_le_gram {x y : X} (h : norm2 x ^ 2 + norm2 y ^ 2 ≤ 2 * pairing2 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_inner x y, dist_nonneg (x := x) (y := y)])

theorem continuous_smul2 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [MetricCone.dist_smul_smul2, MetricCone.dist_scale])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem gram_smul_smul_same (a : ℝ≥0) (x y : X) : pairing2 (a • x) (a • y) = a ^ 2 * pairing2 x y := by
  unfold MetricCone.pairing2
  rw [normOf_smul, normOf_smul, MetricCone.dist_smul_smul2]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem smul_geodesic (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • interp x y t = interp (a • x) (a • y) t := by
  apply eq_geodesic_of_dist_le ht <;>
    simp [MetricCone.dist_smul_smul2, dist_left_geodesic x y ht, dist_geodesic_right x y ht, mul_left_comm]

theorem geodesic_smul_same (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    interp (a • x) (b • x) t = c • x := by
  symm
  apply eq_geodesic_of_dist_le ht <;> rw [MetricCone.dist_scale, MetricCone.dist_scale, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem geodesic_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) : interp 0 x t = t • x := by
  simpa [MetricCone.zero_smul'] using
    geodesic_smul_same x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem mul_gram_le_gram_smul_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * pairing2 x y ≤ pairing2 (a • x) y := by
  have hComparison5 := dist_sq_interp_le (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [geodesic_zero_left x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at hComparison5
  rw [MetricCone.pairing2, MetricCone.pairing2, normOf_smul]
  unfold MetricCone.norm2
  nlinarith

theorem gram_smul_left_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : pairing2 (a • x) y = a * pairing2 x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [MetricCone.zero_smul', gram_zero_left4]
  have h := mul_gram_le_gram_smul_of_le_one ha y (a • x)
  rw [gram_smul_smul_same, inner_comm y, inner_comm y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [mul_gram_le_gram_smul_of_le_one ha x y]

theorem inner_smul_left2 (a : ℝ≥0) (x y : X) : pairing2 (a • x) y = a * pairing2 x y := by
  rcases le_total a 1 with h | h
  · exact gram_smul_left_of_le_one h x y
  have e := gram_smul_left_of_le_one (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem inner_smul_right2 (a : ℝ≥0) (x y : X) : pairing2 x (a • y) = a * pairing2 x y := by
  rw [inner_comm, inner_smul_left2, inner_comm]

theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : pairing2 (a • x) (b • y) = a * b * pairing2 x y := by
  rw [inner_smul_left2, inner_smul_right2, mul_assoc]

theorem nonpos_of_smul_le {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem geodesic_concave_inner (z : X) : isGeodesicConcave (pairing2 z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * pairing2 z x + t * pairing2 z y - pairing2 z (interp x y t)) ≤
      ((1 - t) * norm2 x ^ 2 + t * norm2 y ^ 2 - t * (1 - t) * dist x y ^ 2
        - norm2 (interp x y t) ^ 2) / 2 := fun T => by
    have hComparison5 := dist_sq_interp_le x y (T • z) ht
    simp only [dist_sq_eq_norm_sq_sub_inner (T • z), inner_smul_left2] at hComparison5
    linarith
  linarith [nonpos_of_smul_le key]

theorem norm_sq_geodesic (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    norm2 (interp x y t) ^ 2 =
      (1 - t) ^ 2 * norm2 x ^ 2 + t ^ 2 * norm2 y ^ 2 + 2 * t * (1 - t) * pairing2 x y := by
  have hDistSq := dist_sq_interp_le x y (0 : X) ht
  simp only [dist_comm (0 : X), ← MetricCone.norm2.eq_1, dist_sq_eq_norm_sq_sub_inner x y] at hDistSq
  have hp := geodesic_concave_inner (interp x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (geodesic_concave_inner x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (geodesic_concave_inner y x y t ht) ht.1
  rw [inner_self] at hp hx hy
  rw [inner_comm y x] at hy
  rw [inner_comm (interp x y t) x, inner_comm (interp x y t) y] at hp
  apply le_antisymm <;> nlinarith

end AuxiliaryTheory.MetricCone.MetricCone2
