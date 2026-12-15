/- Reading edition
For four points forming a metric square of side L, studies bilinear geodesic
interpolation, proving Lipschitz bounds and showing interpolated points satisfy exact
planar Euclidean distance formulas inside the square.
-/

module

public import P.Auxiliary.M.MetricSquareGeometryPart2

@[expose] public section

open Set

namespace AuxiliaryTheory

namespace Helpers6
variable {P : Type} {F : TensorValuation P} {G : GeodesicValuation P} {L : ℝ} {A B C D : P}

def squareInterp2 (G : GeodesicValuation P) (A B C D : P) (x y : ℝ) : P := G.interp (G.interp A B x) (G.interp D C x) y

private theorem one_half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_opposite_interpolants_le (hBCLe : G.d B C ≤ L) (hDALe4 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.interp A B x) (G.interp D C x) ≤ L := by
  have := G.d_geodesic_le_weighted_sum A B D C hx
  rw [G.d_comm A D] at this
  nlinarith [hx.1, hx.2]

theorem dist_squareInterp_le_l1 (hABLe : G.d A B ≤ L) (hBCLe : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (hDALe4 : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterp2 G A B C D x y) (squareInterp2 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.d_geodesic_le_weighted_sum (G.interp A B x) (G.interp D C x) (G.interp A B x') (G.interp D C x') hy
  rw [G.d_geodesic_geodesic A B hx hx', G.d_geodesic_geodesic D C hx hx', G.d_comm D C] at h1
  have := G.d_triangle (squareInterp2 G A B C D x y) (squareInterp2 G A B C D x' y) (squareInterp2 G A B C D x' y')
  simp only [squareInterp2] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left hABLe a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (dist_opposite_interpolants_le hBCLe hDALe4 hx') (abs_nonneg (y - y')),
    G.d_geodesic_geodesic (G.interp A B x') (G.interp D C x') hy hy']

theorem dist_geodesic_sq_le_quadratic {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (hWitness : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.interp u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.dist_sq_le_of_segment hr (G.interp_spec u v r hr).1 (G.interp_spec u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left hWitness hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure ControlledApprox (F : TensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem sq_dist_lower_bound_of_collinear {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := dist_sq_convex_of_dist_add F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace IsMetricSquare

theorem dist_opposite_interpolants_eq (h : IsMetricSquare G.toTensorValuation L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.interp A B x) (G.interp D C x) = L := by
  have h1 := G.interp_spec A B x hx
  have h2 := G.interp_spec D C x hx
  rw [h.hABLe] at h1
  rw [G.d_comm D C, h.cd] at h2
  exact le_antisymm (dist_opposite_interpolants_le h.hBCLe.le h.hDALe4.le hx) (h.side_le_opposite_points_dist hx.2 h1.1 h1.2 h2.1 h2.2)

theorem dist_squareInterp_sq_le (h : IsMetricSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : ControlledApprox G.toTensorValuation L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterp2 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.nonneg2
  have e1 := dist_geodesic_sq_le_quadratic hL h.hABLe.ge hx hp.a hp.b
  have e2 := dist_geodesic_sq_le_quadratic hL (by rw [G.d_comm]; exact h.cd.ge) hx hp.d hp.c
  have hSqDiffAux := dist_geodesic_sq_le_quadratic (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.dist_opposite_interpolants_eq hx).ge hy
    (by linarith) (by linarith)
  unfold squareInterp2
  linarith

theorem corner_bounds_a (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D A 0 0 := by
  constructor <;> simp [F.d_self, F.d_comm B A, F.d_comm C A, h.hABLe, h.ac, h.hDALe4] <;> linarith

theorem corner_bounds_b (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D B 1 0 := by
  constructor <;> simp [F.d_self, F.d_comm C B, F.d_comm D B, h.hABLe, h.hBCLe, h.rowSchedule] <;> linarith

theorem corner_bounds_c (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D C 1 1 := by
  constructor <;> simp [F.d_self, F.d_comm D C, h.ac, h.hBCLe, h.cd] <;> linarith

theorem corner_bounds_d (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D D 0 1 := by
  constructor <;> simp [F.d_self, F.d_comm A D, h.hDALe4, h.rowSchedule, h.cd] <;> linarith

theorem corner_bounds_squareInterp (h : IsMetricSquare G.toTensorValuation L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : ControlledApprox G.toTensorValuation L A B C D (squareInterp2 G A B C D x y) x y :=
  ⟨by rw [G.d_comm]; linarith [h.dist_squareInterp_sq_le h.corner_bounds_a hx hy],
    by rw [G.d_comm]; linarith [h.dist_squareInterp_sq_le h.corner_bounds_b hx hy],
    by rw [G.d_comm]; linarith [h.dist_squareInterp_sq_le h.corner_bounds_c hx hy],
    by rw [G.d_comm]; linarith [h.dist_squareInterp_sq_le h.corner_bounds_d hx hy]⟩

private theorem midpoint_dist_eq_of_sq_dist_le {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.d_nonneg p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.d_nonneg p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.d_nonneg q m]
  have := F.d_triangle p m q
  rw [F.d_comm m q] at this ⊢
  constructor <;> linarith

theorem le_dist_opposite_midpoints (h : IsMetricSquare G.toTensorValuation L A B C D) :
    L ≤ G.d (squareInterp2 G A B C D 0 (1 / 2)) (squareInterp2 G A B C D 1 (1 / 2)) := by
  have h0 := h.corner_bounds_squareInterp (x := 0) ⟨le_rfl, zero_le_one⟩ one_half_mem_Icc
  have h1 := h.corner_bounds_squareInterp (x := 1) ⟨zero_le_one, le_rfl⟩ one_half_mem_Icc
  obtain ⟨z₁, z₂⟩ := midpoint_dist_eq_of_sq_dist_le (m := squareInterp2 G A B C D 0 (1 / 2)) h.hDALe4 (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, huOne⟩ := midpoint_dist_eq_of_sq_dist_le (m := squareInterp2 G A B C D 1 (1 / 2)) ((G.d_comm C B).trans h.hBCLe)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.rotate2.rotate2.rotate2.side_le_opposite_points_dist (by norm_num) z₁ z₂ u₁ huOne

theorem midline_dist_sq_ge (h : IsMetricSquare G.toTensorValuation L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (squareInterp2 G A B C D x (1 / 2)) (squareInterp2 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.d_comm]
    linarith
  have l1 := dist_squareInterp_le_l1 h.hABLe.le h.hBCLe.le h.cd.le h.hDALe4.le ⟨le_rfl, zero_le_one⟩ one_half_mem_Icc hx
    one_half_mem_Icc
  have hIntervalAux := dist_squareInterp_le_l1 h.hABLe.le h.hBCLe.le h.cd.le h.hDALe4.le hx' one_half_mem_Icc ⟨zero_le_one, le_rfl⟩
    one_half_mem_Icc
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at hIntervalAux
  set S := squareInterp2 G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.le_dist_opposite_midpoints, G.d_triangle (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.d_triangle (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.nonneg2) key 2]

theorem dist_sq_ge_of_midline_bound (h : IsMetricSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : ControlledApprox G.toTensorValuation L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (squareInterp2 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (squareInterp2 G A B C D x y) p ^ 2 := by
  rcases h.nonneg2.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (squareInterp2 G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (squareInterp2 G A B C D x t) (squareInterp2 G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [squareInterp2, G.d_geodesic_geodesic _ _ ht ht', h.dist_opposite_interpolants_eq hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact sq_dist_lower_bound_of_collinear (s := 1 / 2 - y) hL (by linarith)
      ((hd hy one_half_mem_Icc).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd one_half_mem_Icc h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.dist_squareInterp_sq_le hp hx h1)
      (by ring)
  · exact sq_dist_lower_bound_of_collinear (s := y - 1 / 2) hL (by linarith)
      ((hd hy one_half_mem_Icc).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd one_half_mem_Icc h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.dist_squareInterp_sq_le hp hx h0)
      (by ring)

theorem dist_squareInterp_sq_ge (h : IsMetricSquare G.toTensorValuation L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (squareInterp2 G A B C D x y) (squareInterp2 G A B C D x' y') ^ 2 := by
  have h1 := h.dist_sq_ge_of_midline_bound (h.corner_bounds_squareInterp hx one_half_mem_Icc) hx' hy'
    (by linarith [h.midline_dist_sq_ge hx' hx])
  exact h.dist_sq_ge_of_midline_bound (h.corner_bounds_squareInterp hx' hy') hx hy (by rw [G.d_comm]; linarith)

theorem dist_squareInterp_sq_eq (h : IsMetricSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : ControlledApprox G.toTensorValuation L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterp2 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.dist_squareInterp_sq_le hp hx hy) ?_
  have hb : G.d (squareInterp2 G A B C D ξ η) p = 0 := by
    nlinarith [G.d_nonneg (squareInterp2 G A B C D ξ η) p, h.dist_squareInterp_sq_le hp hξ hη]
  have t := G.d_triangle (squareInterp2 G A B C D x y) p (squareInterp2 G A B C D ξ η)
  rw [G.d_comm p, hb] at t
  linarith [pow_le_pow_left₀ (G.d_nonneg _ _) t 2, h.dist_squareInterp_sq_ge hx hy hξ hη]

end IsMetricSquare

end Helpers6

end AuxiliaryTheory
