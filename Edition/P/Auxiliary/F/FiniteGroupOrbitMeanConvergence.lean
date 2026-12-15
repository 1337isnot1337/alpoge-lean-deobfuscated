/- Reading edition
Bounds the average squared distance from running means of finite group orbit samples to
the fixed-point projection by the initial squared distance divided by sample count.
-/

module

public import P.Auxiliary.C.CatZeroProjectionProperties

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem inv_add_two_mem_Icc (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩

theorem iterMean_succ (x : ℕ → X) (n : ℕ) :
    runningMean x (n + 1) = interp (runningMean x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem iterMean_congr {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    runningMean x n = runningMean y n := by
  induction n with
  | zero => simp [runningMean, h 0 le_rfl]
  | succ n ih =>
    rw [iterMean_succ, iterMean_succ, ih (fun i hi => h i (by omega)), h (n + 1) le_rfl]

theorem recursive_bound_step (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := h.trans (by gcongr)
    _ = R / ((n + 1 : ℕ) + 1) := by
      push_cast
      field_simp
      ring

theorem dist_geodesic_sq_le {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (interp s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have hDist := dist_sq_interp_le s u p hα
  rw [dist_comm p (interp s u α), dist_comm p s, dist_comm p u] at hDist
  rw [dist_comm p u] at h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem fixedPoints_projectable (y : X) : ClosedConvexSet (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_fixedPoint_of_bounded_orbit (G := G) y (∑ g : G, dist (g • y) y)
    (fun g => Finset.single_le_sum (f := fun g : G => dist (g • y) y)
      (fun _ _ => dist_nonneg) (Finset.mem_univ g))
  exact closed_convex_set_fixed_points2 ⟨p, MulAction.mem_fixedPoints.2 hp⟩

theorem dist_smul_proj_eq (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← MulAction.mem_fixedPoints.1 (proj_mem (fixedPoints_projectable (G := G) y) y) g]
  exact _root_.dist_smul g _ _

theorem card_mul_sum_sq_le (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hb := barycenter_variance_le Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [hc.ne']) s
  rw [orbit_barycenter_eq_proj_fixedPoints] at hb
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_smul_proj_eq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, one_div] at hb
  rwa [mul_inv_cancel_left₀ hc.ne', ← div_eq_inv_mul, le_div_iff₀' hc] at hb

theorem sum_dist_geodesic_proj_le (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (interp s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have hsum := Finset.sum_le_sum (s := .univ) fun (g : G) _ =>
    dist_sq_interp_le s (g • y) (proj (MulAction.fixedPoints G X) y) hα
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_smul_proj_eq,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  nlinarith [mul_le_mul_of_nonneg_left (card_mul_sum_sq_le (G := G) y s)
    (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

def randomWalkMean (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  runningMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem randomWalkMean_snoc (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    randomWalkMean y (Fin.snoc g a : Fin (n + 2) → G) = interp (randomWalkMean y g) (a • y) (1 / (n + 2)) := by
  rw [randomWalkMean, randomWalkMean, iterMean_succ]
  congr 1
  · exact iterMean_congr _ fun i hi => by
      simp [Fin.snoc, show i < n + 1 by omega, show i ≤ n + 1 by omega]
  · simp [Fin.snoc]

theorem avg_dist_randomWalkMean_le (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (randomWalkMean y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤
        dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [randomWalkMean, runningMean, dist_smul_proj_eq, hc.ne']
  | succ n ih =>
    refine recursive_bound_step n ih ?_
    have hS := Finset.sum_le_sum (s := .univ) fun (g : Fin (n + 1) → G) _ =>
      sum_dist_geodesic_proj_le (G := G) y (randomWalkMean y g) (inv_add_two_mem_Icc n)
    simp only [← randomWalkMean_snoc] at hS
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right,
      div_le_iff₀ (by positivity)]
    refine hS.trans (le_of_eq ?_)
    simp [← Finset.mul_sum, Finset.sum_add_distrib]
    field_simp
    ring

end Orbit
end CompleteCATZeroSpace
end AuxiliaryTheory
