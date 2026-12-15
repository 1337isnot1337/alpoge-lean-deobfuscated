/- Reading edition
Derives homogeneity and geodesic concavity of the metric Gram pairing and computes the
squared norm along geodesics from endpoint norms and their pairing.
-/

module

public import P.Auxiliary.C.ConeMetricSpacesAndBoxSums
public import P.Auxiliary.G.GeodesicConvexityAndRigidity

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone.MetricCone2
open CompleteCATZeroSpace

section Metric
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem smul_zero2 (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem normOf_nonneg (x : X) : 0 ≤ norm2 x := dist_nonneg

theorem normOf_zero : norm2 (0 : X) = 0 := dist_self _

theorem normOf_smul (a : ℝ≥0) (x : X) : norm2 (a • x) = a * norm2 x := by
  rw [norm2, norm2, ← dist_smul_smul2, smul_zero2]

theorem inner_comm (x y : X) : pairing2 x y = pairing2 y x := by rw [pairing2, pairing2, dist_comm, add_comm]

theorem inner_self (x : X) : pairing2 x x = norm2 x ^ 2 := by simp [pairing2]

theorem inner_zero_right2 (x : X) : pairing2 x 0 = 0 := by simp [pairing2, norm2]

theorem inner_zero_left2 (x : X) : pairing2 0 x = 0 := by rw [inner_comm, inner_zero_right2]

theorem dist_sq_eq_norm_sq_sub_inner (x y : X) : dist x y ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 - 2 * pairing2 x y := by rw [pairing2]; ring

theorem eq_of_norm_le_and_sq_le_gram {x y : X} (h : norm2 x ^ 2 + norm2 y ^ 2 ≤ 2 * pairing2 x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_sq_eq_norm_sq_sub_inner]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_smul2 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul_smul2, ← dist_scale]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem gram_smul_smul_same (a : ℝ≥0) (x y : X) : pairing2 (a • x) (a • y) = a ^ 2 * pairing2 x y := by
  rw [pairing2, pairing2, normOf_smul, normOf_smul, dist_smul_smul2]; ring

end Metric

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem smul_geodesic (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • interp x y t = interp (a • x) (a • y) t := by
  refine eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul_smul2, dist_smul_smul2, dist_left_geodesic x y ht]; ring
  · rw [dist_smul_smul2, dist_smul_smul2, dist_geodesic_right x y ht]; ring

theorem geodesic_smul_same (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    interp (a • x) (b • x) t = c • x := by
  refine (eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_scale, dist_scale, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_scale, dist_scale, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem geodesic_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) : interp 0 x t = t • x := by
  have := geodesic_smul_same x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem mul_gram_le_gram_smul_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * pairing2 x y ≤ pairing2 (a • x) y := by
  have h := dist_sq_interp_le 0 x y (t := a) ⟨a.2, ha⟩
  rw [geodesic_zero_left x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [pairing2, pairing2, normOf_smul]
  simp only [norm2]
  linarith

theorem gram_smul_left_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : pairing2 (a • x) y = a * pairing2 x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', inner_zero_left2]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (mul_gram_le_gram_smul_of_le_one ha x y)
  have h := mul_gram_le_gram_smul_of_le_one ha y (a • x)
  rw [gram_smul_smul_same, inner_comm y, inner_comm y] at h
  linarith

theorem inner_smul_left2 (a : ℝ≥0) (x y : X) : pairing2 (a • x) y = a * pairing2 x y := by
  rcases le_total a 1 with ha | ha
  · exact gram_smul_left_of_le_one ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := gram_smul_left_of_le_one (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem inner_smul_right2 (a : ℝ≥0) (x y : X) : pairing2 x (a • y) = a * pairing2 x y := by
  rw [inner_comm, inner_smul_left2, inner_comm]

theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : pairing2 (a • x) (b • y) = a * b * pairing2 x y := by
  rw [inner_smul_left2, inner_smul_right2, mul_assoc]

theorem nonpos_of_nat_mul_bddAbove {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem geodesic_concave_inner (z : X) : isGeodesicConcave (pairing2 z) := fun x y t ht => by
  refine sub_nonpos.1 (nonpos_of_nat_mul_bddAbove (C := ((1 - t) * norm2 x ^ 2 + t * norm2 y ^ 2 - t * (1 - t) * dist x y ^ 2
    - norm2 (interp x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_sq_interp_le x y (T • z) ht
  simp only [dist_sq_eq_norm_sq_sub_inner (T • z), inner_smul_left2] at h
  linarith

theorem norm_sq_geodesic (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    norm2 (interp x y t) ^ 2 = (1 - t) ^ 2 * norm2 x ^ 2 + t ^ 2 * norm2 y ^ 2 + 2 * t * (1 - t) * pairing2 x y := by
  have hxy := dist_sq_eq_norm_sq_sub_inner x y
  apply le_antisymm
  · have h := dist_sq_interp_le x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [norm2] at h ⊢
    linarith
  · have h₁ := geodesic_concave_inner x x y t ht
    have h₂ := dist_sq_eq_norm_sq_sub_inner x (interp x y t)
    rw [dist_left_geodesic x y ht, mul_pow, hxy] at h₂
    rw [inner_self] at h₁
    linarith

end AuxiliaryTheory.MetricCone.MetricCone2
