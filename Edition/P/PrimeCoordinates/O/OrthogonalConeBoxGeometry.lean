/- Reading edition
Uses midpoint and quadrilateral inequalities to establish squared distance additivity,
Gram decomposition, and interchange of box sums across orthogonal components.
-/

module

public import P.PrimeCoordinates.F.FixedConeProjectionsAndRenamingAverages
import P.Auxiliary.C.ConeMetricMidpoints

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationGeometry2
open MetricCone CompleteCATZeroSpace
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

private theorem half_mem_unit_interval : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem mid_box_of_gram_add {V u u' : X} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (eq_geodesic_of_dist_le half_mem_unit_interval ?_ ?_).symm
  · rw [dist_add_add_of_gram_additive h, ← dist_left_geodesic u u' half_mem_unit_interval]
    exact (dist_box_eq_of_compatible u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [dist_add_add_of_gram_additive h, ← dist_geodesic_right u u' half_mem_unit_interval]
    exact (dist_box_eq_of_compatible (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [MetricCone X] in
theorem mid_eq_mid_of_dist_bounds {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine eq_geodesic_of_dist_le half_mem_unit_interval ?_ ?_
  · have := dist_geodesic_le a b a c half_mem_unit_interval
    rw [dist_self, dist_comm b c] at this
    change dist (interp a b (1 / 2)) (interp a c (1 / 2)) ≤ _
    linarith
  · have := dist_geodesic_le a c d c half_mem_unit_interval
    rw [dist_self] at this
    change dist (interp a c (1 / 2)) (interp d c (1 / 2)) ≤ _
    linarith

omit [MetricCone X] in
theorem quadrilateral_sq_lower_bound {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := mid_eq_mid_of_dist_bounds (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hMidEq : mid b d = mid (mid a b) (mid d c) := by
    rw [mid_comm a b, mid_comm d c] at h₀ ⊢
    exact mid_eq_mid_of_dist_bounds ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := dist_mid_sq_le a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact dist_left_geodesic _ _ half_mem_unit_interval
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact dist_left_geodesic _ _ half_mem_unit_interval
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← hMidEq]; exact dist_left_geodesic _ _ half_mem_unit_interval
  rw [e₀, e₁, e₂] at cn
  linarith

theorem gram_sum_le_gram_box_box (x y x' y' : X) : pairing2 x x' + pairing2 x y' + (pairing2 y x' + pairing2 y y') ≤ pairing2 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := inner_box_left_of_compatible (x' ⊞₂ y') x y
  rw [inner_comm _ x, inner_comm _ y, inner_comm _ (x ⊞₂ y)] at h
  linarith [inner_box_left_of_compatible x x' y', inner_box_left_of_compatible y x' y']

section Prod
variable {𝒦 tangentSet : Set X} (hClosed16 : IsBoxCone 𝒦) (hTangentSet : IsBoxCone tangentSet) (h : ∀ x ∈ 𝒦, ∀ y ∈ tangentSet, pairing2 x y = 0)

include h in
theorem norm_box_add_sq_eq_sum_sq {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ tangentSet) : norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 := by
  rw [normOf_box_sq, h x hx y hy, mul_zero, add_zero]

include h in
theorem dist_sq_box_le_add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ tangentSet) (hy' : y' ∈ tangentSet) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := gram_sum_le_gram_box_box x y x' y'
  rw [h x hx y' hy', inner_comm y x', h x' hx' y hy] at this
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner x, dist_sq_eq_norm_sq_sub_inner y, norm_box_add_sq_eq_sum_sq h hx hy, norm_box_add_sq_eq_sum_sq h hx' hy']
  linarith

include hTangentSet h in
theorem dist_box_same_left {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ tangentSet) (hy' : y' ∈ tangentSet) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [box_comm x, box_comm x]
  exact dist_add_add_of_gram_additive (by rw [h x hx _ (hTangentSet.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include hClosed16 hTangentSet h
theorem dist_sq_box_eq_add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ tangentSet) (hy' : y' ∈ tangentSet) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ tangentSet, pairing2 z (x ⊞₂ x') = pairing2 z x + pairing2 z x' := fun z hz => by
    rw [inner_comm z, inner_comm z, inner_comm z, h _ (hClosed16.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [mid_eq_half_smul_box]; exact hClosed16.smul _ _ (hClosed16.box x hx x' hx')
  have low := quadrilateral_sq_lower_bound (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [mid_box_of_gram_add (add y hy), mid_box_of_gram_add (add y' hy'), dist_box_same_left hTangentSet h mem hy hy'])
    (by rw [dist_box_same_left hTangentSet h hx' hy' hy, dist_comm]) (dist_box_same_left hTangentSet h hx hy hy')
  rw [dist_add_add_of_gram_additive (add y hy)] at low
  have up := dist_sq_box_le_add h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [dist_sq_box_le_add h hx hx' hy hy']

theorem gram_box_eq_add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ tangentSet) (hy' : y' ∈ tangentSet) :
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' := by
  rw [pairing2, dist_sq_box_eq_add hClosed16 hTangentSet h hx hx' hy hy', norm_box_add_sq_eq_sum_sq h hx hy, norm_box_add_sq_eq_sum_sq h hx' hy', pairing2, pairing2]
  ring

theorem box_interchange {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ tangentSet) (hy' : y' ∈ tangentSet) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := hClosed16.box x hx x' hx'
  have hBox := hTangentSet.box y hy y' hy'
  have sq : norm2 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = norm2 ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [norm_box_add_sq_eq_sum_sq h hxx hBox, normOf_box_sq, normOf_box_sq x x', normOf_box_sq y y', norm_box_add_sq_eq_sum_sq h hx hy,
      norm_box_add_sq_eq_sum_sq h hx' hy', gram_box_eq_add hClosed16 hTangentSet h hx hx' hy hy']
    ring
  refine (eq_add_of_norm_le ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 sq).ge ?_).symm
  rw [sq, gram_box_eq_add hClosed16 hTangentSet h hxx hx hBox hy, gram_box_eq_add hClosed16 hTangentSet h hxx hx' hBox hy', norm_box_add_sq_eq_sum_sq h hxx hBox,
    normOf_box_sq x x', normOf_box_sq y y']
  have h₁ := inner_box_left_of_compatible x x x'
  have h₂ := inner_box_left_of_compatible x' x x'
  have h₃ := inner_box_left_of_compatible y y y'
  have h₄ := inner_box_left_of_compatible y' y y'
  rw [inner_self, inner_comm _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [inner_comm x x', inner_comm y y']

end Prod

end AuxiliaryTheory.PrimeCoordinates.FiltrationGeometry2
