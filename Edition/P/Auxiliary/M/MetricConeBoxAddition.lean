/- Reading edition
In complete CAT(0) metric cones, proves norm, pairing, and distance laws for ⊞₂,
writes geodesics and runningMean via box sums, and proves FlatSubcone associativity.
-/

module

public import P.Auxiliary.C.ConeGramHomogeneityAndGeodesics

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone.MetricCone2
open CompleteCATZeroSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, mid_comm]

theorem inner_add_le_inner_box (z x y : X) : pairing2 z x + pairing2 z y ≤ pairing2 z (x ⊞₂ y) := by
  have h := geodesic_concave_inner z x y _ half_mem_Icc
  rw [box, inner_smul_right2, mid, NNReal.coe_ofNat]
  linarith

theorem normOf_box_sq (x y : X) : norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 + 2 * pairing2 x y := by
  rw [box, normOf_smul, mul_pow, mid, norm_sq_geodesic x y half_mem_Icc, NNReal.coe_ofNat]; ring

theorem dist_box_le_add_dist (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geodesic_le x y x' y' half_mem_Icc
  rw [box, box, dist_smul_smul2, mid, mid, NNReal.coe_ofNat]
  linarith

theorem gram_box_self_right (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  have h := dist_sq_eq_norm_sq_sub_inner x (interp x y (1 / 2))
  rw [dist_left_geodesic x y half_mem_Icc, mul_pow, dist_sq_eq_norm_sq_sub_inner x y, norm_sq_geodesic x y half_mem_Icc] at h
  rw [box, inner_smul_right2, mid, NNReal.coe_ofNat]
  linarith

theorem dist_self_box (x y : X) : dist x (x ⊞₂ y) = norm2 y := by
  rw [← pow_left_inj₀ dist_nonneg (normOf_nonneg y) two_ne_zero, dist_sq_eq_norm_sq_sub_inner, gram_box_self_right, normOf_box_sq]; ring

theorem inner_four_point_le (x x' y y' : X) : pairing2 x y - pairing2 x' y - pairing2 x y' + pairing2 x' y' ≤ dist x x' * dist y y' := by
  have h := four_point_cauchy_schwarz_inequality x x' y y'
  simp only [dist_sq_eq_norm_sq_sub_inner] at h
  linarith

theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_box_le_add_dist _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem eq_add_of_norm_le {w x y : X} (h : norm2 w ≤ norm2 (x ⊞₂ y)) (h' : norm2 (x ⊞₂ y) ^ 2 ≤ pairing2 w x + pairing2 w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (normOf_nonneg w) h 2
  have h₂ := inner_add_le_inner_box w x y
  exact eq_of_norm_sq_add_le_two_pairing (by linarith)

theorem eq_box_of_norm_sq_le_and_le_pairing_add {w x y : X} (h : norm2 w ^ 2 ≤ norm2 (x ⊞₂ y) ^ 2) (h' : norm2 (x ⊞₂ y) ^ 2 ≤ pairing2 w x + pairing2 w y) :
    w = x ⊞₂ y := eq_add_of_norm_le (le_of_sq_le_sq h (normOf_nonneg _)) h'

theorem smul_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← smul_geodesic a x y half_mem_Icc, ← mul_smul, ← mul_smul, mul_comm]

theorem smul_box_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, geodesic_smul_same x (c := (a + b) / 2) half_mem_Icc (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem box_zero (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using smul_box_smul_same 1 0 x

theorem geodesic_eq_smul_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : norm2 ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * norm2 x ^ 2 + t ^ 2 * norm2 y ^ 2 + 2 * t * (1 - t) * pairing2 x y := by
    rw [normOf_box_sq, normOf_smul, normOf_smul, inner_smul_smul, h₁, h₂]; ring
  refine eq_box_of_norm_sq_le_and_le_pairing_add (by rw [hn, norm_sq_geodesic x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (geodesic_concave_inner x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (geodesic_concave_inner y x y t ht) ht.1
  rw [inner_self] at hx hy
  rw [inner_comm y x] at hy
  rw [hn, inner_smul_right2, inner_smul_right2, h₁, h₂, inner_comm (interp x y t) x, inner_comm (interp x y t) y]
  linarith

theorem gram_box_smul_self (V x : X) (s : ℝ≥0) : pairing2 V (x ⊞₂ s • V) = pairing2 V x + s * norm2 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', box_zero]
  have h := gram_box_self_right (s • V) x
  rw [box_comm, inner_smul_left2, inner_smul_left2, normOf_smul] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem box_smul_box_smul_add (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : norm2 (x ⊞₂ (s + r) • V) ^ 2 = norm2 x ^ 2 + (s + r) ^ 2 * norm2 V ^ 2 + 2 * (s + r) * pairing2 V x := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm x, NNReal.coe_add]; ring
  refine eq_box_of_norm_sq_le_and_le_pairing_add (le_of_eq ?_) ?_
  · rw [hn, normOf_box_sq, normOf_box_sq, normOf_smul, normOf_smul, inner_smul_right2, inner_smul_right2, inner_comm _ V, inner_comm _ V,
      gram_box_smul_self]
    ring
  · have hx := inner_add_le_inner_box x (x ⊞₂ s • V) (r • V)
    rw [gram_box_self_right, inner_smul_right2, inner_smul_right2, inner_comm x V] at hx
    rw [hn, inner_smul_right2, inner_comm (_ ⊞₂ _) x, inner_comm (_ ⊞₂ _) V, gram_box_smul_self, gram_box_smul_self, NNReal.coe_add]
    linarith

theorem antitone_dist_box_smul (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [box_smul_box_smul_add, dist_self, add_zero] using dist_box_le_add_dist (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem sum_inner_le_inner_sum (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, pairing2 z (x i) ≤ pairing2 z (boxSum x n) := by
  induction n with
  | zero => simp [boxSum, inner_zero_right2]
  | succ n ih =>
    rw [Finset.sum_range_succ, boxSum]
    exact (add_le_add_left ih _).trans (inner_add_le_inner_box _ _ _)

theorem inductiveMean_eq_inv_smul_sum (x : ℕ → X) (n : ℕ) : runningMean x n = ((n : ℝ≥0) + 1)⁻¹ • boxSum x (n + 1) := by
  induction n with
  | zero => simp [runningMean, boxSum, box_comm (0 : X), box_zero]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [runningMean, geodesic_eq_smul_box _ _ ht, ih, ← mul_smul, h₁, h₂, ← smul_box, boxSum.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem box_assoc_of_flat_subcone (h : FlatSubcone K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : norm2 (x ⊞₂ y ⊞₂ z) ^ 2 = norm2 (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [normOf_box_sq, normOf_box_sq, normOf_box_sq, normOf_box_sq, inner_comm _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      inner_comm z x, inner_comm z y]
    ring
  refine eq_box_of_norm_sq_le_and_le_pairing_add hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, inner_self]

end Flat

end AuxiliaryTheory.MetricCone.MetricCone2
