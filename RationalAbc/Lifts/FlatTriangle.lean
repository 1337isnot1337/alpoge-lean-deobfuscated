import RationalAbc.Lifts.MetricCone

/-!
# Rigidity of equality in the CAT(0) inequality

An equality at one interior point forces equality on that side of the
triangle. The key step changes the distinguished vertex by comparing
two descriptions of the centroid. Repeating the argument computes
the distance between points on different sides.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Set
noncomputable section

namespace RationalAbcReading.Lifts.HadamardSpace

variable {X : Type*} [MetricSpace X] [HadamardSpace X]

-- Project 11 · P.M77540 · lines 35–42
theorem geodesic_reverse (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    geodesic x y t = geodesic y x (1 - t) := by
  refine eq_geodesic_of_dist_le ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, dist_geodesic_right x y ht, dist_comm]
  · rw [dist_comm, dist_geodesic_left x y ht, dist_comm, sub_sub_cancel]

theorem mid_comm (x y : X) : mid x y = mid y x := by
  unfold mid
  rw [geodesic_reverse x y (by norm_num : (1/2 : ℝ) ∈ Icc 0 1)]
  norm_num

-- Project 11 · P.M77540 · lines 51–59, first endpoint at zero
theorem geodesic_initial (x y : X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    geodesic x (geodesic x y s) t = geodesic x y (t * s) := by
  have hts : t * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1,
    (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
  refine eq_geodesic_of_dist_le hts ?_ ?_
  · rw [dist_geodesic_left _ _ ht, dist_geodesic_left _ _ hs, mul_assoc]
  · refine (dist_triangle _ (geodesic x y s) y).trans ?_
    rw [dist_geodesic_right _ _ ht, dist_geodesic_left _ _ hs, dist_geodesic_right _ _ hs]
    exact le_of_eq (by ring)

-- Project 11 · P.M16536 · lines 11–12
def CNEquality (z x y : X) (t : ℝ) : Prop :=
  dist z (geodesic x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

namespace CNEquality

variable {z x y : X} {τ t : ℝ}

-- Project 11 · P.M16536 · lines 14–16
theorem symm (h : CNEquality z x y t) (ht : t ∈ Icc (0 : ℝ) 1) : CNEquality z y x (1 - t) := by
  rw [CNEquality, ← geodesic_reverse x y ht, h, dist_comm y x]
  ring

-- Project 11 · P.M16536 · lines 18–29
theorem extend_right (h : CNEquality z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    CNEquality z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have cn := cn_inequality x (geodesic x y t) z hr
  rw [geodesic_initial x y ht hr, h, dist_geodesic_left x y ht] at cn
  exact le_antisymm (cn_inequality x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

-- Project 11 · P.M16536 · lines 31–37
theorem all (h : CNEquality z x y τ) (hτ : τ ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    CNEquality z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.extend_right hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).extend_right (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

-- Project 11 · P.M16536 · lines 39–62
/-- Place q one third of the way from the midpoint of zx toward y.
The CAT(0) inequalities force d(z,q) = 2 d(q,p), where p bisects xy.
This supplies the reverse inequality at the new vertex. -/
theorem rotate_mid (h : CNEquality z x y (1 / 2)) : CNEquality y z x (1 / 2) := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have third : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine le_antisymm (cn_inequality z x y half) ?_
  rw [CNEquality] at h
  have hzu := dist_geodesic_left z x half
  have hxu := dist_geodesic_right z x half
  generalize geodesic z x (1 / 2) = u at hzu hxu ⊢
  have hz := cn_inequality u y z third
  have hx := cn_inequality u y x third
  have hy := dist_geodesic_right u y third
  generalize geodesic u y (1 / 3) = q at hz hx hy
  have hq := cn_inequality x y q half
  have tri := dist_triangle z q (geodesic x y (1 / 2))
  have hp : 0 ≤ dist z (geodesic x y (1 / 2)) := dist_nonneg
  generalize geodesic x y (1 / 2) = p at h hq tri hp
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hp tri 2
  have ratio : dist z q - 2 * dist q p = 0 :=
    (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hp (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

-- Project 11 · P.M16536 · lines 64–67
theorem half_interior : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

theorem rotate (h : CNEquality z x y τ) (hτ : τ ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    CNEquality y z x t :=
  (h.all hτ (Ioo_subset_Icc_self half_interior)).rotate_mid.all half_interior ht

-- Project 11 · P.M16536 · lines 69–83
theorem dist_sq {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (h : CNEquality z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (geodesic z x s) (geodesic z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : CNEquality y z x s := h.rotate hτ hs
  have h₂ : CNEquality y z x (1 / 2 * s) := h.rotate hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₃ : CNEquality y z (geodesic z x s) (1 / 2) := by
    rw [CNEquality, geodesic_initial z x hs (Ioo_subset_Icc_self half_interior), h₂, h₁, dist_geodesic_left z x hs]
    ring
  have h₄ := h₃.rotate half_interior (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [CNEquality, ← geodesic_reverse z y ht, dist_comm (geodesic z x s) y, h₁, dist_comm (geodesic z x s) z,
    dist_geodesic_left z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end CNEquality

end RationalAbcReading.Lifts.HadamardSpace
