/- Reading edition
Computes support functions of triangles, trapezoids and point families augmented by extra
points, giving exact formulas in angle ranges and bounds for small or translated
perturbations of planar configurations.
-/

module

public import P.Auxiliary.S.SupportFunctionAngularIntegrals

@[expose] public section

open Bornology Real
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportFunction
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem triangle_width_eq_half_edge_sum (p q r : EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range ![p, q, r]) θ + supportFunction (Set.range ![p, q, r]) (θ + π) =
      (|directionalProjection θ (p - q)| + |directionalProjection θ (q - r)| + |directionalProjection θ (r - p)|) / 2 := by
  rw [support_triple, support_triple, directional_projection_add_pi, directional_projection_add_pi, directional_projection_add_pi, directional_projection_sub,
    directional_projection_sub, directional_projection_sub]
  rcases abs_cases (directionalProjection θ p - directionalProjection θ q) with ⟨h1, hDistConeLe⟩ | ⟨h1, hDistConeLe⟩ <;>
  rcases abs_cases (directionalProjection θ q - directionalProjection θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (directionalProjection θ r - directionalProjection θ p) with ⟨h3, hDiffSign⟩ | ⟨h3, hDiffSign⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem support_two_levels_cos_nonneg {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    supportFunction (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (directionalProjection θ !₂[a', 0]) (directionalProjection θ !₂[c', L]) := by
  refine le_antisymm (range_support_le fun i => ?_) (max_le
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [directional_projection_coords, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem support_two_levels_cos_nonpos {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    supportFunction (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (directionalProjection θ !₂[a, 0]) (directionalProjection θ !₂[c, L]) := by
  refine le_antisymm (range_support_le fun i => ?_) (max_le
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [directional_projection_coords, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem support_add_base_sin_nonneg (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    supportFunction (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = supportFunction (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (range_support_le ?_) (range_support_le fun v =>
    projection_le_range_support (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact projection_le_range_support k v θ
  · fin_cases j
    · refine le_trans ?_ (projection_le_range_support k i θ)
      simp [directional_projection_coords, directionalProjection, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (projection_le_range_support k i' θ)
      simp [directional_projection_coords, directionalProjection, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem support_add_base_sin_nonpos (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    supportFunction (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (directionalProjection θ !₂[a, -d]) (directionalProjection θ !₂[a', -d]) := by
  refine le_antisymm (range_support_le ?_)
    (max_le (projection_le_range_support (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (projection_le_range_support (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, directional_projection_coords, directional_projection_coords, directionalProjection, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem projection_le_vertical_endpoints {p : EuclideanPlane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    directionalProjection θ p ≤ max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) := by
  rw [directional_projection_zero, directional_projection_coords, directionalProjection, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem support_gain_eq_triangle_gain (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hWitness : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    supportFunction (Set.range fun o : Option V => o.elim b y) θ - supportFunction (Set.range y) θ =
      supportFunction (Set.range ![0, !₂[0, H], b]) θ - supportFunction (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) ≤ supportFunction (Set.range y) θ :=
    max_le (by rw [← hu]; exact projection_le_range_support y u θ) (by rw [← hWitness]; exact projection_le_range_support y v θ)
  rw [range_support_option, support_triple, support_pair]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := projection_le_vertical_endpoints (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : supportFunction (Set.range y) θ = max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) :=
      le_antisymm (range_support_le fun w => projection_le_vertical_endpoints (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (directionalProjection θ b), max_assoc]

theorem mul_cos_le_sin_of_angle_bounds {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have hSLeTheta : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := hSLeTheta.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem base_projection_le_apex {p : EuclideanPlane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    directionalProjection θ p ≤ directionalProjection θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have hMinNonneg := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [directionalProjection, directional_projection_coords, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := mul_cos_le_sin_of_angle_bounds (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := mul_cos_le_sin_of_angle_bounds (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem support_le_translated_union_of_zero (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    supportFunction (Set.range fun o : Option V => o.elim t base) θ ≤
      supportFunction (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine range_support_le ?_
  rintro (_ | v)
  · show directionalProjection θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      projection_le_range_support (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact projection_le_range_support (Sum.elim base fun i => t + k i) (.inl v) θ

theorem support_add_le_translated_union [Nonempty V'] (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane)
    (h : ∀ v, directionalProjection θ (base v) ≤ directionalProjection θ t) :
    supportFunction (Set.range fun o : Option V => o.elim t base) θ + supportFunction (Set.range k) θ ≤
      supportFunction (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : supportFunction (Set.range fun o : Option V => o.elim t base) θ ≤ directionalProjection θ t :=
    range_support_le fun o => by cases o; exacts [le_rfl, h _]
  have h2 : supportFunction (Set.range k) θ ≤
      supportFunction (Set.range (Sum.elim base fun i => t + k i)) θ - directionalProjection θ t :=
    range_support_le fun i => by
      rw [le_sub_iff_add_le, add_comm, ← directional_projection_add]
      exact projection_le_range_support (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem range_support_le_norm_bound [Nonempty V'] {k : V' → EuclideanPlane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    supportFunction (Set.range k) θ ≤ δ :=
  range_support_le fun i => (le_abs_self _).trans ((abs_directional_projection_le_norm θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem range_support_le_small_angle [Nonempty V'] {k : V' → EuclideanPlane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : supportFunction (Set.range k) θ ≤ δ * s := by
  refine range_support_le fun i => ?_
  obtain ⟨hIndexLower, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hDistConeLe : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hDistConeLe
  rw [directionalProjection]
  nlinarith [mul_le_mul_of_nonneg_right hIndexLower hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right hDistConeLe hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end AuxiliaryTheory.PlanarValuation.SupportFunction
