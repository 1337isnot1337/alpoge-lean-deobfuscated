/- Reading edition
Proves midpoint identities in a geodesic setting and shows box sums of cone elements with
flat-space elements behave like orthogonal direct sums for norms, distances and Gram
pairings.
-/

module

public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

import P.Auxiliary.C.ConeMetricMidpointGramIdentities

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.FieldInvariants

open MetricCone CompleteCATZeroSpace

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

section

omit [MetricCone X]

private theorem dist_mid_eq_half (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (dist_left_geodesic x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem mid_eq_mid_of_dist_bounds {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := dist_mid_sq_le (mid a b) (mid d c) (mid a c); have := dist_mid_sq_le a b (mid a c)
  have := dist_mid_sq_le d c (mid a c); have := dist_mid_sq_le a c a; have := dist_mid_sq_le a c c
  have := dist_mid_sq_le a c b; have := dist_mid_sq_le a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem quadrilateral_sq_lower_bound {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := mid_eq_mid_of_dist_bounds (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [mid_comm b a, mid_comm c d]; exact h₀
  have hMidEq : mid b d = mid (mid b a) (mid c d) :=
    mid_eq_mid_of_dist_bounds (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [mid_comm b a, mid_comm c d, ← hac] at hMidEq
  have h := dist_mid_sq_le a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, dist_mid_eq_half, h₀, ← hac,
    dist_mid_eq_half, ← hMidEq, dist_mid_eq_half] at h
  nlinarith

end

theorem mid_box_of_gram_add {V u u' : X} (h : pairing2 V (u ⊞₂ u') = pairing2 V u + pairing2 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := dist_box_eq_of_compatible u V (mid u u') V; have hr := dist_box_eq_of_compatible (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (eq_geodesic_of_dist_le (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [dist_add_add_of_gram_additive h] <;>
    linarith [dist_mid_eq_half u u', mid_comm u' u ▸ dist_mid_eq_half u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem gram_sum_le_gram_box_box (x y x' y' : X) :
    pairing2 x x' + pairing2 x y' + (pairing2 y x' + pairing2 y y') ≤ pairing2 (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [inner_box_left_of_compatible (x ⊞₂ y) x' y', inner_box_left_of_compatible x' x y, inner_box_left_of_compatible y' x y, inner_comm x x', inner_comm y x',
    inner_comm (x ⊞₂ y) x', inner_comm x y', inner_comm y y', inner_comm (x ⊞₂ y) y']

section Prod

variable {𝒦 subsetK : Set X} (hCone5 : IsBoxCone 𝒦) (hTangentK : IsBoxCone subsetK) (h : ∀ x ∈ 𝒦, ∀ y ∈ subsetK, pairing2 x y = 0)

include h

theorem norm_box_add_sq_eq_sum_sq {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ subsetK) :
    norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 := by
  linarith [normOf_box_sq x y, h x hx y hy]

theorem dist_sq_box_le_add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ subsetK) (hy' : y' ∈ subsetK) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [gram_sum_le_gram_box_box x y x' y', h x hx y' hy', inner_comm y x', h x' hx' y hy,
    dist_sq_eq_norm_sq_sub_inner (x ⊞₂ y) (x' ⊞₂ y'), dist_sq_eq_norm_sq_sub_inner x x', dist_sq_eq_norm_sq_sub_inner y y',
    norm_box_add_sq_eq_sum_sq h hx hy, norm_box_add_sq_eq_sum_sq h hx' hy']

include hTangentK in
theorem dist_box_same_left {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ subsetK) (hy' : y' ∈ subsetK) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [box_comm x y, box_comm x y']
  apply dist_add_add_of_gram_additive
  rw [h x hx _ (hTangentK.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include hCone5 hTangentK

theorem dist_sq_box_eq_add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ subsetK) (hy' : y' ∈ subsetK) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ subsetK, ∀ u ∈ 𝒦, pairing2 v u = 0 := fun v hWitness u hu => (inner_comm v u).trans (h u hu v hWitness)
  have hmid : ∀ v ∈ subsetK, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v hWitness =>
    mid_box_of_gram_add (by rw [ho v hWitness _ (hCone5.box x hx x' hx'), ho v hWitness x hx, ho v hWitness x' hx', add_zero])
  have hMidMem : mid x x' ∈ 𝒦 := by rw [mid_eq_half_smul_box]; exact hCone5.smul _ _ (hCone5.box x hx x' hx')
  have hsum :=
    quadrilateral_sq_lower_bound (by rw [hmid y hy, hmid y' hy']; exact dist_box_same_left hTangentK h hMidMem hy hy')
    (by rw [dist_box_same_left hTangentK h hx' hy' hy, dist_comm]) (dist_box_same_left hTangentK h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [box_comm x, box_comm x']; exact dist_box_same_left hCone5 ho hy hx hx'] at hsum
  linarith [dist_sq_box_le_add h hx hx' hy hy', dist_comm x' x ▸ dist_sq_box_le_add h hx' hx hy hy']

theorem gram_box_eq_add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ subsetK) (hy' : y' ∈ subsetK) :
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' := by
  simp only [pairing2]
  linarith [dist_sq_box_eq_add hCone5 hTangentK h hx hx' hy hy', norm_box_add_sq_eq_sum_sq h hx hy,
    norm_box_add_sq_eq_sum_sq h hx' hy']

theorem box_interchange {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ subsetK) (hy' : y' ∈ subsetK) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [normOf_box_sq (x ⊞₂ y) (x' ⊞₂ y'), norm_box_add_sq_eq_sum_sq h hx hy,
    norm_box_add_sq_eq_sum_sq h hx' hy', gram_box_eq_add hCone5 hTangentK h hx hx' hy hy', normOf_box_sq x x', normOf_box_sq y y',
    norm_box_add_sq_eq_sum_sq h (hCone5.box x hx x' hx') (hTangentK.box y hy y' hy'),
    gram_sum_le_gram_box_box (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    pairing2.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', inner_comm y x, inner_comm y' x, inner_comm y x', inner_comm y' x',
    inner_comm x' x, inner_comm y' y, gram_sum_le_gram_box_box x y x x', gram_sum_le_gram_box_box x y y y', gram_sum_le_gram_box_box x' y' x x',
    gram_sum_le_gram_box_box x' y' y y', inner_self x, inner_self y, inner_self x', inner_self y']

end Prod

end AuxiliaryTheory.PrimeCoordinates.FieldInvariants
