import RationalAbc.Lifts.BoxTranslation
import RationalAbc.Lifts.ConvexBalls

/-!
# Orthogonal cones form a metric product

Take two subsets closed under scaling and box addition. Assume every
cross pairing vanishes. The norm of a box sum then satisfies Pythagoras.
For distances the same calculation gives only the upper bound.
For the reverse bound, use the rectangle with corners x+y, x′+y,
x′+y′, x+y′. The sides and the line between their midpoints retain
their lengths. The CAT(0) inequality at the common diagonal midpoint
forces equality in both diagonal estimates.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Set
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Lifts.MetricCone

open HadamardSpace

variable {X : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M28661 · lines 20–23
structure BoxCone (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ c : ℝ≥0, ∀ x ∈ K, c • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K

-- Project 11 · P.M39748 · line 15
private theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

-- Project 11 · P.M39748 · lines 17–23
theorem mid_box_eq_of_additive {v x x' : X}
    (h : coneInner v (x ⊞₂ x') = coneInner v x + coneInner v x') :
    mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := by
  refine (eq_geodesic_of_dist_le half_mem ?_ ?_).symm
  · rw [dist_box_eq_of_additive h, ← dist_geodesic_left x x' half_mem]
    exact (dist_box_le x v (mid x x') v).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [dist_box_eq_of_additive h, ← dist_geodesic_right x x' half_mem]
    exact (dist_box_le (mid x x') v x' v).trans_eq (by rw [dist_self, add_zero, mid])

-- Project 11 · P.M39748 · lines 25–36
omit [MetricCone X] in
theorem diagonal_mid {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine eq_geodesic_of_dist_le half_mem ?_ ?_
  · have h := dist_geodesic_le a b a c half_mem
    rw [dist_self, dist_comm b c] at h
    change dist (geodesic a b (1 / 2)) (geodesic a c (1 / 2)) ≤ _
    linarith
  · have h := dist_geodesic_le a c d c half_mem
    rw [dist_self] at h
    change dist (geodesic a c (1 / 2)) (geodesic d c (1 / 2)) ≤ _
    linarith

-- Project 11 · P.M39748 · lines 38–53
omit [MetricCone X] in
theorem diagonal_lower_bound {a b c d : X} {β : ℝ}
    (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β) (h₂ : dist a d = β) :
    2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac := diagonal_mid (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have bd : mid b d = mid (mid a b) (mid d c) := by
    rw [mid_comm a b, mid_comm d c] at h₀ ⊢
    exact diagonal_mid ((dist_comm _ _).trans (h₂.trans h₀.symm)).le
      ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn : dist (mid (mid a b) (mid d c)) (mid a b) ^ 2 ≤
      (1 - 1 / 2) * dist (mid (mid a b) (mid d c)) a ^ 2 +
      1 / 2 * dist (mid (mid a b) (mid d c)) b ^ 2 - 1 / 2 * (1 - 1 / 2) * dist a b ^ 2 :=
    cn_inequality a b _ half_mem
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]
    exact dist_geodesic_left _ _ half_mem
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]
    exact dist_geodesic_left _ _ half_mem
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← bd]
    exact dist_geodesic_left _ _ half_mem
  rw [e₀, e₁, e₂] at cn
  linarith

-- Project 11 · P.M39748 · lines 55–58
theorem coneInner_box_lower_bound (x y x' y' : X) :
    coneInner x x' + coneInner x y' + (coneInner y x' + coneInner y y') ≤ coneInner (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := coneInner_add_le_box (x' ⊞₂ y') x y
  rw [coneInner_comm _ x, coneInner_comm _ y, coneInner_comm _ (x ⊞₂ y)] at h
  linarith [coneInner_add_le_box x x' y', coneInner_add_le_box y x' y']

namespace BoxCone

variable {K L : Set X} (hK : BoxCone K) (hL : BoxCone L)
  (orth : ∀ x ∈ K, ∀ y ∈ L, coneInner x y = 0)

-- Project 11 · P.M39748 · lines 63–65
include orth in
theorem norm_sq {x y : X} (hx : x ∈ K) (hy : y ∈ L) :
    coneNorm (x ⊞₂ y) ^ 2 = coneNorm x ^ 2 + coneNorm y ^ 2 := by
  rw [coneNorm_box_sq, orth x hx y hy, mul_zero, add_zero]

-- Project 11 · P.M39748 · lines 67–73
include orth in
theorem dist_sq_le {x x' y y' : X} (hx : x ∈ K) (hx' : x' ∈ K) (hy : y ∈ L) (hy' : y' ∈ L) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have h := coneInner_box_lower_bound x y x' y'
  rw [orth x hx y' hy', coneInner_comm y x', orth x' hx' y hy] at h
  rw [dist_sq_eq, dist_sq_eq x, dist_sq_eq y, norm_sq orth hx hy, norm_sq orth hx' hy']
  linarith

-- Project 11 · P.M39748 · lines 75–79
include hL orth in
theorem dist_left {x y y' : X} (hx : x ∈ K) (hy : y ∈ L) (hy' : y' ∈ L) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [box_comm x, box_comm x]
  exact dist_box_eq_of_additive (by rw [orth x hx _ (hL.box y hy y' hy'), orth x hx y hy, orth x hx y' hy', add_zero])

include hK hL orth

-- Project 11 · P.M39748 · lines 81–93
theorem product_dist_sq {x x' y y' : X} (hx : x ∈ K) (hx' : x' ∈ K) (hy : y ∈ L) (hy' : y' ∈ L) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ L, coneInner z (x ⊞₂ x') = coneInner z x + coneInner z x' := fun z hz => by
    rw [coneInner_comm z, coneInner_comm z, coneInner_comm z,
      orth _ (hK.box x hx x' hx') z hz, orth x hx z hz, orth x' hx' z hz, add_zero]
  have mem : mid x x' ∈ K := by rw [mid_eq_half_smul_box]; exact hK.smul _ _ (hK.box x hx x' hx')
  have low := diagonal_lower_bound (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [mid_box_eq_of_additive (add y hy), mid_box_eq_of_additive (add y' hy'), dist_left hL orth mem hy hy'])
    (by rw [dist_left hL orth hx' hy' hy, dist_comm]) (dist_left hL orth hx hy hy')
  rw [dist_box_eq_of_additive (add y hy)] at low
  have up := dist_sq_le orth hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [dist_sq_le orth hx hx' hy hy']

-- Project 11 · P.M39748 · lines 95–98
theorem product_inner {x x' y y' : X} (hx : x ∈ K) (hx' : x' ∈ K) (hy : y ∈ L) (hy' : y' ∈ L) :
    coneInner (x ⊞₂ y) (x' ⊞₂ y') = coneInner x x' + coneInner y y' := by
  rw [coneInner, product_dist_sq hK hL orth hx hx' hy hy', norm_sq orth hx hy, norm_sq orth hx' hy',
    coneInner, coneInner]
  ring

-- Project 11 · P.M39748 · lines 100–116
theorem product_box {x x' y y' : X} (hx : x ∈ K) (hx' : x' ∈ K) (hy : y ∈ L) (hy' : y' ∈ L) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := hK.box x hx x' hx'
  have hyy := hL.box y hy y' hy'
  have sq : coneNorm ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = coneNorm ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [norm_sq orth hxx hyy, coneNorm_box_sq, coneNorm_box_sq x x', coneNorm_box_sq y y', norm_sq orth hx hy,
      norm_sq orth hx' hy', product_inner hK hL orth hx hx' hy hy']
    ring
  refine (eq_box_of_coneNorm_le_of_coneInner ((sq_eq_sq₀ (coneNorm_nonneg _) (coneNorm_nonneg _)).1 sq).ge ?_).symm
  rw [sq, product_inner hK hL orth hxx hx hyy hy, product_inner hK hL orth hxx hx' hyy hy', norm_sq orth hxx hyy,
    coneNorm_box_sq x x', coneNorm_box_sq y y']
  have h₁ := coneInner_add_le_box x x x'
  have h₂ := coneInner_add_le_box x' x x'
  have h₃ := coneInner_add_le_box y y y'
  have h₄ := coneInner_add_le_box y' y y'
  rw [coneInner_self, coneInner_comm _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [coneInner_comm x x', coneInner_comm y y']

end BoxCone

end RationalAbcReading.Lifts.MetricCone
