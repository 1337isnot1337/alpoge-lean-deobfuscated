/- Reading edition
Defines metric squares with equal sides and diagonals √2 times the side, proves their
symmetries and a criterion from diagonal sums, and derives distance lower bounds for
interpolated points.
-/

module

public import P.Auxiliary.G.GeodesicInterpolationInterfacePart2

@[expose] public section

open Set

namespace AuxiliaryTheory

namespace Helpers6
variable {P : Type}

theorem dist_sq_convex_of_dist_add (F : TensorValuation P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.d_nonneg x c
  have hq := h₂ ▸ F.d_nonneg c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.dist_sq_le_of_segment (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure IsMetricSquare (F : TensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  hABLe : F.d A B = L
  hBCLe : F.d B C = L
  cd : F.d C D = L
  hDALe4 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  rowSchedule : F.d B D ^ 2 = 2 * L ^ 2

theorem square_of_diagonal_sum_ge (F : TensorValuation P) {L : ℝ} {A B C D : P} (hABLe : F.d A B ≤ L) (hBCLe : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (hDALe4 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    IsMetricSquare F L A B C D := by
  have q := F.distance_bounds A B C D
  have n := F.d_nonneg
  have hL := (n A B).trans hABLe
  have hSquaredLe := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hSquaredLe
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s hABLe; have := s hBCLe; have := s cd; have := s hDALe4
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at hSquaredLe q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t hABLe (by nlinarith), t hBCLe (by nlinarith), t cd (by nlinarith), t hDALe4 (by nlinarith), ac,
    e ▸ ac⟩

namespace IsMetricSquare
variable {F : TensorValuation P} {G : GeodesicValuation P} {L : ℝ} {A B C D : P}

theorem nonneg2 (h : IsMetricSquare F L A B C D) : 0 ≤ L := h.hABLe ▸ F.d_nonneg A B

theorem rotate2 (h : IsMetricSquare F L A B C D) : IsMetricSquare F L B C D A :=
  ⟨h.hBCLe, h.cd, h.hDALe4, h.hABLe, h.rowSchedule, F.d_comm A C ▸ h.ac⟩

theorem reflect3 (h : IsMetricSquare F L A B C D) : IsMetricSquare F L B A D C :=
  ⟨F.d_comm A B ▸ h.hABLe, F.d_comm D A ▸ h.hDALe4, F.d_comm C D ▸ h.cd, F.d_comm B C ▸ h.hBCLe, h.rowSchedule, h.ac⟩

private theorem one_half_mem_Icc2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem half_side_sq_le_midpoint_dist_sq (h : IsMetricSquare G.toTensorValuation L A B C D) : L ^ 2 / 2 ≤ G.d (G.interp A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.interp_spec A C _ one_half_mem_Icc2
  have k := G.dist_sq_le_of_segment one_half_mem_Icc2 h₁ h₂ D
  rw [G.d_comm A D, h.hDALe4, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.d_nonneg _ _) (G.d_triangle B (G.interp A C (1 / 2)) D) 2
  rw [h.rowSchedule, G.d_comm B] at t
  nlinarith [sq_nonneg (G.d (G.interp A C (1 / 2)) B - G.d (G.interp A C (1 / 2)) D)]

theorem diagonal_dist_to_corner_lower (h : IsMetricSquare G.toTensorValuation L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.interp A C t) B := by
  rcases h.nonneg2.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.d_nonneg _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.d_nonneg A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.d_geodesic_geodesic A C ht one_half_mem_Icc2
  rw [abs_of_nonpos (by linarith)] at e
  have k := dist_sq_convex_of_dist_add G.toTensorValuation e (G.interp_spec A C _ one_half_mem_Icc2).2 (by rw [(G.interp_spec A C t ht).2]; ring) B
  rw [G.d_comm C B, h.hBCLe] at k
  have k' : (1 - t) * G.d (G.interp A C (1 / 2)) B ^ 2 ≤ G.d (G.interp A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.half_side_sq_le_midpoint_dist_sq (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.interp A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.d_nonneg (G.interp A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem side_point_dist_sq_lower (h : IsMetricSquare G.toTensorValuation L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.nonneg2
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.interp_spec A C t ht
    have c := G.dist_sq_le_of_segment ht e₁ e₂ u
    rw [h₁, h.ac, G.d_comm C u] at c
    have hGroupRelation := G.d_triangle (G.interp A C t) u B
    rw [h₂] at hGroupRelation
    have w := mul_le_mul_of_nonneg_left (by linarith [h.diagonal_dist_to_corner_lower t0.le t1] :
      (r - t) * L ≤ G.d (G.interp A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.interp A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem side_le_opposite_points_dist (h : IsMetricSquare G.toTensorValuation L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (compatPair : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.reflect3.side_point_dist_sq_lower (u := z) (r := 1 - r) (by linarith) (by rw [G.d_comm, z₂])
    (by rw [G.d_comm, z₁]; ring)
  have c₂ := h.rotate2.rotate2.side_point_dist_sq_lower (u := u) (r := 1 - r) (by linarith) (by rw [G.d_comm, compatPair])
    (by rw [G.d_comm, u₁]; ring)
  have q := G.distance_bounds A z u D
  rw [z₁, G.d_comm u D, u₁, h.hDALe4, G.d_comm A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.d_nonneg z u, h.nonneg2]

end IsMetricSquare

end Helpers6

end AuxiliaryTheory
