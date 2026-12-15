/- Reading edition
Studies the half perimeter of bounded planar sets as half the integral of the support
function, proving monotonicity, convex hull invariance, Minkowski additivity, scaling,
explicit polygon formulas and perturbation bounds.
-/

module

public import P.SpecialSubvarieties.T.TwoModuleReexportHub
public import P.Auxiliary.P.PlanarSupportFunctionIntegralsPart2
import P.Auxiliary.S.SupportFunctionsOfSpecialConfigurations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
open SupportFunction hiding continuous_supportFun
variable {V V' : Type} [Fintype V] [Fintype V']

theorem halfSupport_eq_halfPerimeter (y : V → EuclideanPlane) : halfSupportIntegral y = halfSupportIntegral2 (Set.range y) := by
  simp only [Flat.halfSupportIntegral, halfSupportIntegral2, range_support_eq_iSup]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuous_supportFun (hK : Bornology.IsBounded K) : Continuous (supportFunction K) :=
  SupportFunction.continuous_supportFun hK

theorem halfPerimeter_singleton (p : EuclideanPlane) : halfSupportIntegral2 {p} = 0 := by
  simp only [halfSupportIntegral2, support_singleton, integral_projection_full_period, zero_div]

private theorem halfPerimeter_empty : halfSupportIntegral2 ∅ = 0 := by simp [halfSupportIntegral2, support_empty]

private theorem halfPerimeter_mono_of_nonempty (h : K ⊆ K') (hNonzero : K.Nonempty)
    (hK' : Bornology.IsBounded K') : halfSupportIntegral2 K ≤ halfSupportIntegral2 K' := by
  simpa using half_support_le_of_projection_error (hK'.subset h) hK' 0 0 fun θ => by
    simpa [directional_projection_zero] using support_mono2 h hNonzero hK' θ

theorem halfPerimeter_nonneg (hK : Bornology.IsBounded K) : 0 ≤ halfSupportIntegral2 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact halfPerimeter_empty.ge
  · exact (halfPerimeter_singleton p).ge.trans (halfPerimeter_mono_of_nonempty (by simpa using hp) ⟨p, rfl⟩ hK)

theorem halfPerimeter_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : halfSupportIntegral2 K ≤ halfSupportIntegral2 K' := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · exact halfPerimeter_empty.le.trans (halfPerimeter_nonneg hK')
  · exact halfPerimeter_mono_of_nonempty h hNonzero hK'

theorem halfPerimeter_convexHull (hK : Bornology.IsBounded K) : halfSupportIntegral2 (convexHull ℝ K) = halfSupportIntegral2 K := by
  rw [halfSupportIntegral2, halfSupportIntegral2, support_convex_hull hK]

private theorem halfPerimeter_pair (p q : EuclideanPlane) : halfSupportIntegral2 (Set.range ![p, q]) = dist p q := by
  simp only [halfSupportIntegral2, support_pair, integral_max_projection_full_period]; ring

theorem dist_le_halfPerimeter (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ halfSupportIntegral2 K := by
  rw [← halfPerimeter_pair]
  exact halfPerimeter_mono (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem halfPerimeter_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : halfSupportIntegral2 (K + K') = halfSupportIntegral2 K + halfSupportIntegral2 K' := by
  simp only [halfSupportIntegral2, support_add2 hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_supportFun hK).intervalIntegrable _ _)
    ((continuous_supportFun hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem halfPerimeter_smul (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral2 (t • K) = t * halfSupportIntegral2 K := by
  simp only [halfSupportIntegral2, support_nonneg_smul K ht, intervalIntegral.integral_const_mul]; ring

theorem halfPerimeter_le_of_near (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : halfSupportIntegral2 K ≤ halfSupportIntegral2 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · rw [halfPerimeter_empty]; exact add_nonneg (halfPerimeter_nonneg hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine half_support_le_of_projection_error hK hK' 0 δ fun θ => support_le_of_projection_le hNonzero fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [projection_le_add_dist θ p q, projection_le_support hK' hq θ, directional_projection_zero θ]

theorem exists_finite_approx2 (hK : Bornology.IsBounded K) (hNonzero : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ halfSupportIntegral2 K - ε ≤ halfSupportIntegral2 S := by
  obtain ⟨t, htSub, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have hApprox : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set EuclideanPlane), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := hNonzero
  refine ⟨htf.toFinset, ?_, by simpa using htSub, ?_⟩
  · obtain ⟨q, hq, -⟩ := hApprox p hp
    exact ⟨q, by simpa using hq⟩
  · have := halfPerimeter_le_of_near (Finset.finite_toSet _).isBounded (by positivity) hApprox
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem upper_add_lower_eq (y : V → EuclideanPlane) : upperHalfSupportIntegral y + lowerHalfSupportIntegral y = halfSupportIntegral y := by
  rw [halfSupport_eq_halfPerimeter, halfSupportIntegral2, upperHalfSupportIntegral, lowerHalfSupportIntegral, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (continuous_range_support y).intervalIntegrable _ _

theorem halfSupport_nonneg (y : V → EuclideanPlane) : 0 ≤ halfSupportIntegral y := by
  rw [halfSupport_eq_halfPerimeter]; exact halfPerimeter_nonneg (bounded_finite_range y)

theorem halfSupport_mono_hull (y : V → EuclideanPlane) (y' : V' → EuclideanPlane)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : halfSupportIntegral y ≤ halfSupportIntegral y' := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, ← halfPerimeter_convexHull (bounded_finite_range y')]
  exact halfPerimeter_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (bounded_finite_range y'))

theorem halfSupport_congr_range (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y = Set.range y') :
    halfSupportIntegral y = halfSupportIntegral y' := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, h]

theorem halfSupport_smul (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral (fun v => t • y v) = t * halfSupportIntegral y := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, ← halfPerimeter_smul (bounded_finite_range y) ht, Set.smul_set_range]

theorem halfSupport_translate (y : V → EuclideanPlane) (c : EuclideanPlane) : halfSupportIntegral (fun v => y v + c) = halfSupportIntegral y := by
  cases isEmpty_or_nonempty V
  · exact congrArg halfSupportIntegral (funext fun v => isEmptyElim v)
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, halfSupportIntegral2, halfSupportIntegral2]
  simp only [range_support_translate]
  rw [intervalIntegral.integral_add ((continuous_range_support y).intervalIntegrable _ _)
    ((continuous_projection_angle c).intervalIntegrable _ _), integral_projection_full_period, add_zero]

theorem halfSupport_const (p : EuclideanPlane) : halfSupportIntegral (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [halfSupport_eq_halfPerimeter, Set.range_eq_empty, halfPerimeter_empty]
  · rw [halfSupport_eq_halfPerimeter, Set.range_const, halfPerimeter_singleton]

theorem halfSupport_le_of_close (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    halfSupportIntegral y ≤ halfSupportIntegral y' + Real.pi * δ := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter]
  exact halfPerimeter_le_of_near (bounded_finite_range y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem halfSupport_pair (p q : EuclideanPlane) : halfSupportIntegral ![p, q] = dist p q := by rw [halfSupport_eq_halfPerimeter, halfPerimeter_pair]

theorem halfSupport_triple (p q r : EuclideanPlane) : halfSupportIntegral ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |directionalProjection θ d| := fun d => (continuous_projection_angle d).abs
  have h2 := twice_half_support_eq_width_integral (bounded_finite_range ![p, q, r])
  simp only [triangle_width_eq_half_edge_sum] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    integral_abs_projection_half_period, integral_abs_projection_half_period, integral_abs_projection_half_period] at h2
  · rw [halfSupport_eq_halfPerimeter, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem dist_plane_eq_sqrt (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, plane_norm_eq_sqrt]; congr 1; simp; ring

theorem halfSupport_trapezoid {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    halfSupportIntegral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := twice_half_support_split (bounded_finite_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [interval_integral_congr_on_Icc (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => support_two_levels_cos_nonneg ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    interval_integral_congr_on_Icc (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => support_two_levels_cos_nonpos ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    integral_max_projection_half_period, integral_max_projection_half_period, dist_plane_eq_sqrt, dist_plane_eq_sqrt,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [halfSupport_eq_halfPerimeter]; simp at h2 ⊢; linarith

theorem sqrt_sq_add_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem coord_le_upper (k : V → EuclideanPlane) (i : V) : k i 1 ≤ upperHalfSupportIntegral k := by
  have := interval_integral_mono_of_continuous Real.pi_pos.le (continuous_projection_angle (k i)) (continuous_range_support k)
    fun θ _ => projection_le_range_support k i θ
  rw [integral_projection_zero_pi] at this
  rw [upperHalfSupportIntegral]; linarith

theorem neg_coord_le_lower (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ lowerHalfSupportIntegral k := by
  have := interval_integral_mono_of_continuous (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (continuous_projection_angle (k i))
    (continuous_range_support k) fun θ _ => projection_le_range_support k i θ
  rw [integral_projection_pi_two_pi] at this
  rw [lowerHalfSupportIntegral]; linarith

theorem upper_translate [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) :
    upperHalfSupportIntegral (fun v => k v + c) = upperHalfSupportIntegral k + c 1 := by
  simp only [upperHalfSupportIntegral, range_support_translate]
  rw [intervalIntegral.integral_add ((continuous_range_support k).intervalIntegrable _ _)
    ((continuous_projection_angle c).intervalIntegrable _ _), integral_projection_zero_pi]; ring

theorem halfSupport_add_base (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    halfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperHalfSupportIntegral k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have haLe : a ≤ a' := hi ▸ (h i).2.1
  have hUpperIntegralEq : upperHalfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperHalfSupportIntegral k := by
    rw [upperHalfSupportIntegral, upperHalfSupportIntegral, interval_integral_congr_on_Icc Real.pi_pos.le fun θ hθ => support_add_base_sin_nonneg k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have hHeightEq : lowerHalfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [lowerHalfSupportIntegral, interval_integral_congr_on_Icc (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => support_add_base_sin_nonpos k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, integral_max_projection_half_period, dist_plane_eq_sqrt]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 haLe)]; ring
  rw [← upper_add_lower_eq, hUpperIntegralEq, hHeightEq]; ring

theorem halfSupport_lift_lower_bound (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    halfSupportIntegral (fun o : Option V => o.elim !₂[0, H] base) + upperHalfSupportIntegral k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      halfSupportIntegral (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, hi0⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hi0 ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := support_le_translated_union_of_zero base k !₂[0, H] ⟨i0, hi0⟩
  let f θ := supportFunction (Set.range B) θ - supportFunction (Set.range A) θ - supportFunction (Set.range k) θ
  have hf : Continuous f := ((continuous_range_support B).sub (continuous_range_support A)).sub
    (continuous_range_support k)
  have hIntLower := const_mul_length_le_integral hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, range_support_le_small_angle hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have hIntNonneg := const_mul_length_le_integral hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [support_add_le_translated_union base k !₂[0, H] (θ := θ) fun v =>
      base_projection_le_apex hH hϖ hY (hb v) hθ.1 hθ.2]
  have hIntTail := const_mul_length_le_integral (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, range_support_le_norm_bound (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (upperHalfSupportIntegral B - upperHalfSupportIntegral A - upperHalfSupportIntegral k) := by
    simp only [f, upperHalfSupportIntegral]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (continuous_range_support _).intervalIntegrable _ _
      | exact ((continuous_range_support _).sub (continuous_range_support _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : lowerHalfSupportIntegral A ≤ lowerHalfSupportIntegral B := by
    rw [lowerHalfSupportIntegral, lowerHalfSupportIntegral]; gcongr
    exact interval_integral_mono_of_continuous (by linarith [Real.pi_pos]) (continuous_range_support A)
      (continuous_range_support B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← upper_add_lower_eq A, ← upper_add_lower_eq B]
  nlinarith

theorem halfSupport_option_sub (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hWitness : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    halfSupportIntegral (fun o : Option V => o.elim b y) - halfSupportIntegral y = halfSupportIntegral ![0, !₂[0, H], b] - H := by
  have e := support_gain_eq_triangle_gain y hu hWitness hy b hb
  have key := le_antisymm
    (half_support_sub_le_of_support_sub_le (bounded_finite_range _) (bounded_finite_range _) (bounded_finite_range _)
      (bounded_finite_range _) fun θ => (e θ).le)
    (half_support_sub_le_of_support_sub_le (bounded_finite_range _) (bounded_finite_range _) (bounded_finite_range _)
      (bounded_finite_range _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [hWitness] using (hy v).2.1
  have hE : halfSupportIntegral ![(0 : EuclideanPlane), !₂[0, H]] = H := by
    rw [halfSupport_pair, dist_comm, dist_zero_right, plane_norm_eq_sqrt]; simp [Real.sqrt_sq hH]
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, key, ← halfSupport_eq_halfPerimeter ![(0 : EuclideanPlane), !₂[0, H]], hE]

theorem exists_flat_restriction (F : Flat) (h : F.PositivelyHomogeneous) : ∃ G : Flat, G.PositivelyHomogeneous ∧
    ∀ x : LabeledTensor EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : EuclideanPlane → EuclideanPlane := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [dist_plane_eq_sqrt, dist_eq_norm, plane_norm_eq_sqrt]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : EuclideanPlane), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.toTensorValuation.comap2 r, fun p q => by rw [TensorValuation.comap_d, F.distEq, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end AuxiliaryTheory.PlanarValuation
