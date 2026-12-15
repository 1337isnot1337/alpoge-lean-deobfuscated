/- Reading edition
Proves pseudometric facts for tensor valuations and geodesic interpolation estimates,
including endpoint distances, a CAT(0)-style squared distance inequality, weighted joint
convexity, and convexity of distance to interpolated points.
-/

module

public import P.Auxiliary.F.FlatValuationCompactnessAndHomogenizationPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace PlaneGeometry2
variable {P : Type}

theorem d_eq_of_d_eq_zero_left (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  linarith [F.d_triangle x y w, F.d_triangle y x w, F.d_comm x y]

theorem d_eq_of_d_eq_zero_right (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.d_comm w x, F.d_comm w y, d_eq_of_d_eq_zero_left F h]

theorem d_le_of_sq_le_sq (F : TensorValuation P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.d_nonneg x y) hb two_ne_zero).1 h

theorem d_le_of_segment_distances (F : TensorValuation P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.d_triangle x v z
  have h2 := F.d_triangle v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.d_comm v x, F.d_nonneg x v]
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine d_le_of_sq_le_sq F (by nlinarith [F.d_nonneg x z, F.d_nonneg v z, hr.1]) ?_
  nlinarith [F.dist_sq_le_of_segment hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : GeodesicValuation P)

theorem d_left_geodesic (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.interp p q r) = r * G.d p q :=
  (G.interp_spec p q r hr).1

theorem d_geodesic_right (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) q = (1 - r) * G.d p q :=
  (G.interp_spec p q r hr).2

theorem d_geodesic_zero_left (p q : P) : G.d (G.interp p q 0) p = 0 := by
  rw [G.d_comm, d_left_geodesic G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem d_geodesic_sq_le (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.interp p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.dist_sq_le_of_segment hr (d_left_geodesic G p q hr) (d_geodesic_right G p q hr) z

theorem d_geodesic_eq_zero_of_le {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.interp p q r) = 0 := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.d_nonneg p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.d_nonneg c q) h₂ 2
  have h := d_geodesic_sq_le G p q hr c
  rw [G.d_comm q c] at h
  rw [G.d_comm]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.d_nonneg (G.interp p q r) c]

theorem d_geodesic_geodesic (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) (G.interp p q s) = |r - s| * G.d p q := by
  have h := d_geodesic_sq_le G p q hr (G.interp p q s)
  rw [d_left_geodesic G p q hs, G.d_comm q, d_geodesic_right G p q hs] at h
  refine le_antisymm (d_le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (G.d_nonneg p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.d_nonneg p q), ← abs_mul, sub_mul,
      ← d_left_geodesic G p q hr, ← d_left_geodesic G p q hs]
    have := G.d_triangle p (G.interp p q s) (G.interp p q r)
    have := G.d_triangle p (G.interp p q r) (G.interp p q s)
    have := G.d_comm (G.interp p q s) (G.interp p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem d_geodesic_same_left_le (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) (G.interp p q' r) ≤ r * G.d q q' := by
  have h₁ := d_geodesic_sq_le G p q hr (G.interp p q' r)
  have h₂ := d_geodesic_sq_le G p q' hr q
  rw [d_left_geodesic G p q' hr, G.d_comm q] at h₁
  rw [G.d_comm q' q] at h₂
  refine d_le_of_sq_le_sq _ (mul_nonneg hr.1 (G.d_nonneg q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem d_geodesic_same_right_le (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) (G.interp p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h₁ := d_geodesic_sq_le G p q hr (G.interp p' q r)
  have h₂ := d_geodesic_sq_le G p' q hr p
  rw [G.d_comm q, d_geodesic_right G p' q hr, G.d_comm p] at h₁
  rw [G.d_comm p' p, G.d_comm q p] at h₂
  refine d_le_of_sq_le_sq _ (mul_nonneg hr' (G.d_nonneg p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

theorem d_geodesic_le_weighted_sum (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) (G.interp p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.d_triangle (G.interp p q r) (G.interp p q' r) (G.interp p' q' r), d_geodesic_same_left_le G p q q' hr,
    d_geodesic_same_right_le G p p' q' hr]

theorem convexOn_d_geodesic (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.interp a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := d_le_of_segment_distances G.toTensorValuation (x := G.interp a b x) (v := G.interp a b y)
    (c := G.interp a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.d_comm q, G.d_comm q, G.d_comm q]
  · rw [d_geodesic_geodesic G a b hx ht, d_geodesic_geodesic G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [d_geodesic_geodesic G a b ht hy, d_geodesic_geodesic G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem exists_differentiableAt_d_geodesic (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.interp a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.d_nonneg a b⟩ (fun s => G.d q (G.interp a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← d_geodesic_geodesic G a b (hI hs) (hI ht)]
    have := G.d_triangle q (G.interp a b t) (G.interp a b s)
    have := G.d_triangle q (G.interp a b s) (G.interp a b t)
    have := G.d_comm (G.interp a b t) (G.interp a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end PlaneGeometry2

end AuxiliaryTheory
