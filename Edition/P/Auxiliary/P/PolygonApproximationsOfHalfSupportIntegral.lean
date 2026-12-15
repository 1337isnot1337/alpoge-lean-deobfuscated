/- Reading edition
Relates the half support integral of a finite planar point family to support functions,
proves its symmetry under negation, and builds enclosing polygons with perimeter near
twice it and inscribed cube-like subset sums.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFrameworkPart2
import P.Auxiliary.P.ProjectionIntegralWidthBounds
import P.Auxiliary.P.PlanarSupportPointPolygonApproximation

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace Flat
open PlanarValuation PlanarValuation.SupportFunction FourPointObstruction.PlanarSupportGeometry Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem half_support_integral_eq_range (y : V → EuclideanPlane) : halfSupportIntegral y = halfSupportIntegral2 (Set.range y) := by
  simp [halfSupportIntegral, halfSupportIntegral2, range_support_eq_iSup]

theorem half_support_integral_neg (y : V → EuclideanPlane) : halfSupportIntegral (fun v => -y v) = halfSupportIntegral y := by
  have h θ : supportFunction (Set.range fun v => -y v) θ = supportFunction (Set.range y) (θ + π) := by
    simp [range_support_eq_iSup, cos_add_pi, sin_add_pi]
  rw [half_support_integral_eq_range, half_support_integral_eq_range, halfSupportIntegral2, halfSupportIntegral2]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (supportFunction (Set.range y)), zero_add, add_comm (2 * π),
    (support_periodic _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def squareThickening (y : V → EuclideanPlane) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem projection_add_le_thickened_support (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    directionalProjection θ (y v) + δ ≤ supportFunction (Set.range (squareThickening y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := projection_le_range_support (squareThickening y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [squareThickening, directional_projection_add, directional_projection_coords, key] at this
  nlinarith

private theorem thickened_half_integral_le (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    halfSupportIntegral2 (Set.range (squareThickening y δ)) ≤ halfSupportIntegral2 (Set.range y) + π * (2 * δ) := by
  refine half_support_le_of_projection_error (bounded_finite_range _) (bounded_finite_range y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine range_support_le fun q => ?_
  simp only [squareThickening, directional_projection_add, directional_projection_coords, directional_projection_zero]
  linarith [projection_le_range_support y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem exists_enclosing_polygon (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (halfSupportIntegral y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, hSupportBound7, hExistsWitness2⟩ :=
    exists_closed_support_approximation (squareThickening y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convex_hull_of_projection_le ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := hExistsWitness2 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [projection_add_le_thickened_support y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, half_support_integral_eq_range, hs]
    linarith [thickened_half_integral_le y hδ, sum_norm_le_of_projection_bound (bounded_finite_range _) hSupportBound7]

private theorem exists_midpoint_realizing_width (y : V → EuclideanPlane) (θ : ℝ) : ∃ q : V × V,
    supportFunction (Set.range y) θ + supportFunction (Set.range y) (θ + π) =
      2 * directionalProjection θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_periodic_path y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).support_eq_projection, (hP (θ + π)).support_eq_projection, ← hu, ← hw, directional_projection_add_pi]
  simp [directionalProjection, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem centered_subset_projection_le {n : ℕ} (e : Fin n → EuclideanPlane) (b : Fin n → Bool) (θ : ℝ) :
    4 * directionalProjection θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |directionalProjection θ (e i)| := by
  let L : EuclideanPlane →+ ℝ := AddMonoidHom.mk' (directionalProjection θ) (directional_projection_add θ)
  have hL (p : EuclideanPlane) : directionalProjection θ p = L p := rfl
  have h (i : Fin n) : 4 * directionalProjection θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * directionalProjection θ ((1 / 4 : ℝ) • e i) ≤ |directionalProjection θ (e i)| := by
    split_ifs <;> simp only [directional_projection_smul, directional_projection_zero] <;>
      linarith [le_abs_self (directionalProjection θ (e i)), neg_le_abs (directionalProjection θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem exists_inscribed_subset_sums (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      halfSupportIntegral y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, hSupportBound7, hExistsWitness2⟩ := exists_closed_support_approximation y (by positivity : 0 < ε / π)
  set e : Fin n → EuclideanPlane := fun i => p (i + 1) - p i
  have hsum (f : EuclideanPlane → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine mem_convex_hull_of_projection_le (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := exists_midpoint_realizing_width y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := centered_subset_projection_le e b θ
    rw [hsum fun x => |directionalProjection θ x|] at this
    linarith [hSupportBound7 θ]
  · have hw (φ : ℝ) : 2 * (supportFunction (Set.range y) φ + supportFunction (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |directionalProjection φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := hExistsWitness2 φ
      obtain ⟨j, hj, h2⟩ := hExistsWitness2 (φ + π)
      have := two_mul_abs_sub_le_closed_variation (fun k => directionalProjection φ (p k)) (congrArg (directionalProjection φ) hpn) hi hj
      simp only [← directional_projection_sub, directional_projection_add_pi] at this h2
      linarith [le_abs_self (directionalProjection φ (p i - p j)), directional_projection_sub φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), half_support_integral_eq_range]
    norm_num
    linarith [support_integral_le_of_width_bound (bounded_finite_range y) hw]

end Flat

end AuxiliaryTheory
