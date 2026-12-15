/- Reading edition
Treats the box sum as twice the geodesic midpoint and derives commutativity, gram
superadditivity, a norm expansion, Lipschitz continuity, scaling laws, characterizations
by gram inequalities, and associativity on flat subcones.
-/

module

public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone.MetricCone2
open CompleteCATZeroSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

private lemma box_eq_two_smul_midpoint (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • interp x y (1 / 2) := rfl

theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (mid_comm x y)

theorem inner_box_left_of_compatible (z x y : X) : pairing2 z x + pairing2 z y ≤ pairing2 z (x ⊞₂ y) := by
  have := geodesic_concave_inner z x y (1 / 2) half_mem_Icc
  rw [box_eq_two_smul_midpoint, inner_smul_right2]; push_cast; linarith

theorem normOf_box_sq (x y : X) : norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 + 2 * pairing2 x y := by
  rw [box_eq_two_smul_midpoint, normOf_smul, mul_pow, norm_sq_geodesic x y half_mem_Icc]; push_cast; ring

theorem dist_box_eq_of_compatible (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := dist_geodesic_le x y x' y' half_mem_Icc
  rw [box_eq_two_smul_midpoint, box_eq_two_smul_midpoint, MetricCone.dist_smul_smul2]; push_cast; linarith

theorem gram_box_self_right (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  have e := dist_sq_eq_norm_sq_sub_inner x (interp x y (1 / 2))
  rw [dist_left_geodesic x y half_mem_Icc] at e
  rw [box_eq_two_smul_midpoint, inner_smul_right2]; push_cast
  linarith [norm_sq_geodesic x y half_mem_Icc, dist_sq_eq_norm_sq_sub_inner x y]

theorem dist_self_box (x y : X) : dist x (x ⊞₂ y) = norm2 y := by
  have e := dist_sq_eq_norm_sq_sub_inner x (x ⊞₂ y)
  rw [normOf_box_sq, gram_box_self_right] at e
  exact (sq_eq_sq₀ dist_nonneg (normOf_nonneg y)).1 (by linarith)

theorem inner_four_point_le (x x' y y' : X) :
    pairing2 x y - pairing2 x' y - pairing2 x y' + pairing2 x' y' ≤ dist x x' * dist y y' := by
  linarith [CompleteCATZeroSpace.normalize_to_quadric x x' y y', dist_sq_eq_norm_sq_sub_inner x y, dist_sq_eq_norm_sq_sub_inner x' y, dist_sq_eq_norm_sq_sub_inner x y',
    dist_sq_eq_norm_sq_sub_inner x' y']

theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [dist_box_eq_of_compatible p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem eq_box_of_norm_sq_le_and_gram_le {w x y : X} (h : norm2 w ^ 2 ≤ norm2 (x ⊞₂ y) ^ 2)
    (h' : norm2 (x ⊞₂ y) ^ 2 ≤ pairing2 w x + pairing2 w y) :
    w = x ⊞₂ y :=
  eq_of_norm_le_and_sq_le_gram (by linarith [inner_box_left_of_compatible w x y])

theorem eq_add_of_norm_le {w x y : X} (h : norm2 w ≤ norm2 (x ⊞₂ y))
    (h' : norm2 (x ⊞₂ y) ^ 2 ≤ pairing2 w x + pairing2 w y) : w = x ⊞₂ y :=
  eq_box_of_norm_sq_le_and_gram_le (pow_le_pow_left₀ (normOf_nonneg w) h 2) h'

theorem smul_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box_eq_two_smul_midpoint, box_eq_two_smul_midpoint, ← MetricCone2.smul_geodesic a x y half_mem_Icc, smul_smul, smul_smul, mul_comm]

theorem smul_box_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := geodesic_smul_same x (a := a) (b := b) (c := (a + b) / 2) half_mem_Icc (by push_cast; ring)
  rw [box_eq_two_smul_midpoint, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem box_zero (x : X) : x ⊞₂ 0 = x := by
  have := smul_box_smul_same (1 : ℝ≥0) 0 x
  rwa [one_smul, MetricCone.zero_smul', add_zero, one_smul] at this

theorem geodesic_eq_smul_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := inner_box_left_of_compatible x (a • x) (b • y)
  have hy := inner_box_left_of_compatible y (a • x) (b • y)
  have hp := normOf_box_sq (a • x) (b • y)
  rw [inner_smul_right2, inner_smul_right2, inner_self, ha, hb] at hx
  rw [inner_smul_right2, inner_smul_right2, inner_self, inner_comm y x, ha, hb] at hy
  rw [normOf_smul, normOf_smul, inner_smul_smul, ha, hb] at hp
  apply eq_of_norm_le_and_sq_le_gram
  rw [norm_sq_geodesic x y ht, hp, inner_comm (interp x y t)]
  have hg := geodesic_concave_inner (a • x ⊞₂ b • y) x y t ht
  rw [inner_comm _ x, inner_comm _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem gram_box_smul_self (V x : X) (s : ℝ≥0) : pairing2 V (x ⊞₂ s • V) = pairing2 V x + s * norm2 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [MetricCone.zero_smul', box_zero]
  have h := gram_box_self_right (s • V) x
  rw [box_comm (s • V) x, inner_smul_left2, inner_smul_left2, normOf_smul] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem box_smul_box_smul_add (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := inner_box_left_of_compatible x (x ⊞₂ s • V) (r • V)
  rw [gram_box_self_right, inner_comm x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply eq_box_of_norm_sq_le_and_gram_le <;>
    simp only [normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm _ V, gram_box_smul_self] at h ⊢ <;>
    push_cast <;> linarith

theorem antitone_dist_box_smul (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← box_smul_box_smul_add, ← box_smul_box_smul_add]
  simpa using dist_box_eq_of_compatible (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem sum_inner_le_inner_sum (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, pairing2 z (x i) ≤ pairing2 z (boxSum x n) := by
  induction n with
  | zero => simp [MetricCone.boxSum, inner_zero_right2]
  | succ n ih =>
    rw [Finset.sum_range_succ, MetricCone.boxSum]
    linarith [inner_box_left_of_compatible z (boxSum x n) (x n)]

theorem inductiveMean_eq_inv_smul_sum (x : ℕ → X) (n : ℕ) :
    runningMean x n = ((n : ℝ≥0) + 1)⁻¹ • boxSum x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [box_comm, box_zero]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [CompleteCATZeroSpace.runningMean, ih, geodesic_eq_smul_box _ _ hτ, smul_smul, e1, e2, ← smul_box]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem box_assoc_of_flat_subcone (h : FlatSubcone K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, pairing2 c (x ⊞₂ y ⊞₂ z) = pairing2 c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [inner_self] at h1
  rw [inner_self, inner_comm] at h2
  exact eq_of_norm_le_and_sq_le_gram (by linarith)

end Flat

end AuxiliaryTheory.MetricCone.MetricCone2
