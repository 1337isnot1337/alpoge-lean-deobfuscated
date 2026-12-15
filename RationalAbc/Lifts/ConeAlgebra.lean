import RationalAbc.Lifts.MetricCone
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Geodesic and box algebra in a Hadamard metric cone

Reading edition of Alpöge–Anonymous–Claude, project 11.

The CAT(0) inequality controls squared distances along geodesics. Radial
homogeneity turns this inequality into concavity of the polar pairing.
The resulting lower bound matches the upper bound from the CAT(0)
inequality at the vertex. This gives an exact quadratic law for the norm.

The operation `x ⊞₂ y` doubles the geodesic midpoint. Its squared norm
has the usual quadratic expansion, even when the cone has curvature.
The polar pairing is superadditive under this operation.

On a flat cone, superadditivity becomes equality. Both ways to group
three terms then have the same pairing with every point of the cone.
The distance identity forces the two results to coincide.
-/

open Set
open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.MetricCone

open HadamardSpace

scoped infixl:65 " ⊞₂ " => box

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

section GeodesicAlgebra

-- Project 11 · P.M50574 · lines 105–111
/-- A real number whose nonnegative multiples have a common upper bound
must be nonpositive. This removes the bounded error term in the scaled
CAT(0) inequality without a limiting argument. -/
private theorem nonpos_of_forall_nnreal_mul_le {d C : ℝ}
    (h : ∀ T : ℝ≥0, (T : ℝ) * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd' : 0 < d := not_le.mp hd
  have hC : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C :=
    h ⟨(C + 1) / d, div_nonneg (by linarith) hd'.le⟩
  rw [div_mul_cancel₀ _ hd'.ne'] at h₁
  linarith

-- Project 11 · P.M50574 · lines 113–118
/-- The polar pairing with a fixed point is concave along geodesics.

Apply the CAT(0) inequality with test point `T • z`. The quadratic
terms in `T` cancel. Radial homogeneity makes the remaining pairing
defect linear in `T`, while its upper bound is independent of `T`.
Thus the defect cannot be positive. -/
theorem coneInner_concave (z x y : X) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * coneInner z x + t * coneInner z y ≤
      coneInner z (geodesic x y t) := by
  refine sub_nonpos.mp
    (nonpos_of_forall_nnreal_mul_le
      (C := ((1 - t) * coneNorm x ^ 2 + t * coneNorm y ^ 2 -
        t * (1 - t) * dist x y ^ 2 -
        coneNorm (geodesic x y t) ^ 2) / 2) ?_)
  intro T
  have h := cn_inequality x y (T • z) ht
  simp only [dist_sq_eq (T • z), coneInner_smul_left] at h
  linarith

-- Project 11 · P.M50574 · lines 120–132
/-- The squared radial norm follows an exact quadratic law.

The CAT(0) inequality at the vertex gives the upper bound. For the
reverse bound, pair the geodesic point with its first endpoint.
Concavity and the exact distance from that endpoint recover the same
quadratic expression. -/
theorem coneNorm_geodesic_sq (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    coneNorm (geodesic x y t) ^ 2 =
      (1 - t) ^ 2 * coneNorm x ^ 2 +
      t ^ 2 * coneNorm y ^ 2 +
      2 * t * (1 - t) * coneInner x y := by
  have hxy := dist_sq_eq x y
  apply le_antisymm
  · have h := cn_inequality x y 0 ht
    rw [dist_comm 0 (geodesic x y t), dist_comm 0 x,
      dist_comm 0 y, hxy] at h
    simp only [coneNorm] at h ⊢
    linarith
  · have h₁ := coneInner_concave x x y t ht
    have h₂ := dist_sq_eq x (geodesic x y t)
    rw [dist_geodesic_left x y ht, mul_pow, hxy] at h₂
    rw [coneInner_self] at h₁
    linarith

end GeodesicAlgebra

section BoxAlgebra

-- Project 11 · P.M10674 · lines 47–48
/-- Doubling the midpoint converts geodesic concavity into
superadditivity of the polar pairing. This estimate retains the
direction needed for distance upper bounds. -/
theorem coneInner_add_le_box (z x y : X) :
    coneInner z x + coneInner z y ≤ coneInner z (x ⊞₂ y) := by
  have h := coneInner_concave z x y (1 / 2) (by norm_num)
  rw [box, mid, coneInner_smul_right, NNReal.coe_ofNat]
  linarith

-- Project 11 · P.M10674 · lines 47–48
/-- The squared norm of a box sum has the exact quadratic expansion.
The factor four from doubling the midpoint cancels the denominators
in the geodesic norm law. -/
theorem coneNorm_box_sq (x y : X) :
    coneNorm (x ⊞₂ y) ^ 2 =
      coneNorm x ^ 2 + coneNorm y ^ 2 + 2 * coneInner x y := by
  rw [box, mid, coneNorm_smul, NNReal.coe_ofNat, mul_pow,
    coneNorm_geodesic_sq x y (t := 1 / 2) (by norm_num)]
  ring

-- Project 11 · P.M10674 · lines 54–54
/-- The two endpoint orders specify the same midpoint. Uniqueness of
the geodesic point therefore gives commutativity of the box sum. -/
theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hm : geodesic x y (1 / 2) = geodesic y x (1 / 2) := by
    refine eq_geodesic_of_dist_le ht ?_ ?_
    · rw [dist_comm y (geodesic x y (1 / 2)),
        dist_geodesic_right x y ht, dist_comm y x]
      linarith
    · rw [dist_comm (geodesic x y (1 / 2)) x,
        dist_geodesic_left x y ht, dist_comm y x]
      linarith
  rw [box, box, mid, mid, hm]

-- Project 11 · P.M10674 · lines 49–50
/-- Adding `y` moves `x` through exactly the radial norm of `y`.

The midpoint has a known distance from `x`. Expand its pairing with
`x` before doubling it. The quadratic norm law then cancels every
term except the squared norm of `y`. -/
theorem dist_self_box (x y : X) :
    dist x (x ⊞₂ y) = coneNorm y := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hs : dist x (x ⊞₂ y) ^ 2 = coneNorm y ^ 2 := by
    rw [box, mid, dist_sq_eq, coneNorm_smul, mul_pow,
      coneInner_smul_right, NNReal.coe_ofNat]
    unfold coneInner
    rw [dist_geodesic_left x y ht, coneNorm_geodesic_sq x y ht]
    unfold coneInner
    ring
  have hx : 0 ≤ dist x (x ⊞₂ y) := dist_nonneg
  have hy : 0 ≤ coneNorm y := dist_nonneg
  nlinarith

-- Project 11 · P.M10674 · lines 55–55
/-- The vertex contributes zero displacement. -/
@[simp] theorem box_zero (x : X) : x ⊞₂ 0 = x := by
  have h := dist_self_box x 0
  rw [coneNorm, dist_self] at h
  exact (eq_of_dist_eq_zero h).symm

-- Project 11 · P.M10674 · lines 56–56
/-- Commutativity makes the vertex a left identity as well. -/
@[simp] theorem zero_box (x : X) : 0 ⊞₂ x = x := by
  rw [box_comm, box_zero]

-- Project 11 · P.M10674 · lines 47–50
/-- The superadditivity estimate is exact when the test point is the
first summand. The displacement identity determines the pairing. -/
private theorem coneInner_self_box (x y : X) :
    coneInner x (x ⊞₂ y) = coneNorm x ^ 2 + coneInner x y := by
  have h := dist_sq_eq x (x ⊞₂ y)
  rw [dist_self_box, coneNorm_box_sq] at h
  linarith

-- Project 11 · P.M10674 · lines 76–77
/-- A norm bound and a pairing lower bound identify a box sum.

Superadditivity bounds the pairing with the entire sum from below.
The distance expansion then bounds a nonnegative square by zero. -/
theorem eq_box_of_coneNorm_le_of_coneInner {w x y : X}
    (h : coneNorm w ≤ coneNorm (x ⊞₂ y))
    (h' : coneNorm (x ⊞₂ y) ^ 2 ≤ coneInner w x + coneInner w y) :
    w = x ⊞₂ y := by
  have hw : 0 ≤ coneNorm w := dist_nonneg
  have hs := pow_le_pow_left₀ hw h 2
  have hp := coneInner_add_le_box w x y
  have hd : dist w (x ⊞₂ y) ^ 2 ≤ 0 := by
    rw [dist_sq_eq]
    linarith
  exact eq_of_dist_eq_zero
    ((pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm hd (sq_nonneg _)))

-- Project 11 · P.M10674 · lines 57–57
/-- Radial scaling distributes over the box sum.

Both candidates have the same squared norm. Pairing the scaled sum
with its scaled endpoints gives the full squared norm. These two
facts determine the sum, including at scale zero. -/
theorem smul_box (a : ℝ≥0) (x y : X) :
    a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  have hn : coneNorm (a • (x ⊞₂ y)) ^ 2 =
      coneNorm (a • x ⊞₂ a • y) ^ 2 := by
    rw [coneNorm_smul, mul_pow, coneNorm_box_sq, coneNorm_box_sq,
      coneNorm_smul, coneNorm_smul, coneInner_smul_left,
      coneInner_smul_right]
    ring
  refine eq_box_of_coneNorm_le_of_coneInner
    (le_of_sq_le_sq hn.le (show 0 ≤ coneNorm (a • x ⊞₂ a • y) from
      dist_nonneg)) ?_
  have hx : coneInner (x ⊞₂ y) x =
      coneNorm x ^ 2 + coneInner x y := by
    rw [coneInner_comm, coneInner_self_box]
  have hy : coneInner (x ⊞₂ y) y =
      coneNorm y ^ 2 + coneInner x y := by
    rw [coneInner_comm, box_comm x y, coneInner_self_box,
      coneInner_comm y x]
  rw [← hn, coneNorm_smul, mul_pow, coneNorm_box_sq]
  simp only [coneInner_smul_left, coneInner_smul_right, hx, hy]
  exact le_of_eq (by ring)

-- Project 11 · P.M10674 · lines 58–58
/-- Box addition on one ray agrees with addition of its nonnegative
parameters. Homogeneity reduces the norm and pairing calculations
to the scalar identity `(a + b)² = a² + b² + 2ab`. -/
theorem box_smul_add (a b : ℝ≥0) (x : X) :
    a • x ⊞₂ b • x = (a + b) • x := by
  have hn : coneNorm ((a + b) • x) ^ 2 =
      coneNorm (a • x ⊞₂ b • x) ^ 2 := by
    rw [coneNorm_smul, NNReal.coe_add, coneNorm_box_sq,
      coneNorm_smul, coneNorm_smul, coneInner_smul_left,
      coneInner_smul_right, coneInner_self]
    ring
  symm
  refine eq_box_of_coneNorm_le_of_coneInner
    (le_of_sq_le_sq hn.le (show 0 ≤ coneNorm (a • x ⊞₂ b • x) from
      dist_nonneg)) ?_
  rw [← hn]
  simp only [coneNorm_smul, coneInner_smul_left,
    coneInner_smul_right, coneInner_self, NNReal.coe_add]
  exact le_of_eq (by ring)

-- Project 11 · P.M10674 · lines 47–49
/-- Adding a common summand cannot increase distance.

Expand both squared norms and apply superadditivity to the cross
pairing. The terms involving the common summand cancel. Curvature
can only decrease the remaining squared distance. -/
private theorem dist_box_right_le (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  have h₁ := coneInner_add_le_box (x ⊞₂ y) x' y
  have h₂ := coneInner_add_le_box x' x y
  rw [coneInner_comm (x ⊞₂ y) x',
    coneInner_comm (x ⊞₂ y) y] at h₁
  rw [coneInner_comm x' x] at h₂
  have hy : coneInner y (x ⊞₂ y) =
      coneNorm y ^ 2 + coneInner x y := by
    rw [box_comm x y, coneInner_self_box, coneInner_comm y x]
  rw [hy] at h₁
  rw [dist_sq_eq, dist_sq_eq x x', coneNorm_box_sq,
    coneNorm_box_sq]
  linarith

-- Project 11 · P.M10674 · lines 49–49
/-- The box operation is nonexpansive in each argument. Change one
summand at a time and apply the triangle inequality. -/
theorem dist_box_le (x y x' y' : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle (x ⊞₂ y) (x' ⊞₂ y) (x' ⊞₂ y')).trans ?_
  refine add_le_add (dist_box_right_le x x' y) ?_
  rw [box_comm x' y, box_comm x' y']
  exact dist_box_right_le y y' x'

-- Project 11 · P.M10674 · lines 61–62
/-- A geodesic point is the box sum of its two weighted endpoints.

The exact norm law determines the norm of the candidate. The two
endpoint distances determine its pairings with the weighted terms.
Together they identify the candidate with the box sum. -/
theorem geodesic_eq_box (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    geodesic x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hn : coneNorm (geodesic x y t) ^ 2 =
      coneNorm ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 := by
    rw [coneNorm_geodesic_sq x y ht, coneNorm_box_sq,
      coneNorm_smul, coneNorm_smul, coneInner_smul_left,
      coneInner_smul_right, Real.coe_toNNReal _ ht₁,
      Real.coe_toNNReal _ ht₀]
    ring
  refine eq_box_of_coneNorm_le_of_coneInner
    (le_of_sq_le_sq hn.le
      (show 0 ≤ coneNorm ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y)
        from dist_nonneg)) ?_
  rw [← hn, coneInner_smul_right, coneInner_smul_right,
    Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₀]
  unfold coneInner
  rw [dist_comm (geodesic x y t) x, dist_geodesic_left x y ht,
    dist_geodesic_right x y ht, coneNorm_geodesic_sq x y ht]
  unfold coneInner
  exact le_of_eq (by ring)

-- Project 11 · P.M10674 · lines 63–64
/-- Scaling the box sum by one half recovers the original midpoint. -/
theorem mid_eq_half_smul_box (x y : X) :
    mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  rw [box, ← mul_smul]
  have h : (1 / 2 : ℝ≥0) * (2 : ℝ≥0) = 1 := by
    ext
    push_cast
    norm_num
  rw [h, one_smul]

end BoxAlgebra

section WeightedDistance

-- Project 11 · P.M07101 · lines 27–33
omit [HadamardSpace X] in
/-- Expand a weighted sum of squared distances around a test point.

The weights sum to one, so the squared norm of the test point occurs
exactly once. This identity separates the radial contribution from
the polar pairing in finite barycenter estimates. -/
theorem sum_weighted_dist_sq {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (x : ι → X) (h₁ : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      coneNorm u ^ 2 + ∑ i ∈ s, w i * coneNorm (x i) ^ 2 -
        2 * ∑ i ∈ s, w i * coneInner (x i) u := by
  rw [← one_mul (coneNorm u ^ 2), ← h₁, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [dist_sq_eq, coneInner_comm u (x i)]
  ring

end WeightedDistance

section FlatConeAlgebra

-- Project 11 · P.M70436 · lines 25–29
/-- A flat cone contains the vertex and is closed under radial scaling
and box addition. Within this set, the polar pairing is additive.

The additivity condition removes the possible strict inequality in
`coneInner_add_le_box`. It supplies the linear identities needed to
regroup box sums. -/
structure FlatCone (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
    coneInner z (x ⊞₂ y) = coneInner z x + coneInner z y

namespace FlatCone

variable {K : Set X}

-- Project 11 · P.M10674 · lines 52–53
/-- Box addition is associative on a flat cone.

Closure places both grouped sums in the cone. Additivity gives equal
pairings with every test point in the cone. Taking each grouped sum
as a test point shows that their squared distance is zero. -/
theorem box_assoc (h : FlatCone K) {x y z : X}
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hyz := h.box y hy z hz
  have hL := h.box (x ⊞₂ y) hxy z hz
  have hR := h.box x hx (y ⊞₂ z) hyz
  have hp : ∀ u ∈ K,
      coneInner u (x ⊞₂ y ⊞₂ z) =
        coneInner u (x ⊞₂ (y ⊞₂ z)) := by
    intro u hu
    rw [h.add (x ⊞₂ y) hxy z hz u hu,
      h.add x hx y hy u hu,
      h.add x hx (y ⊞₂ z) hyz u hu,
      h.add y hy z hz u hu,
      add_assoc]
  have h₁ := hp (x ⊞₂ y ⊞₂ z) hL
  have h₂ := hp (x ⊞₂ (y ⊞₂ z)) hR
  rw [coneInner_self] at h₁
  rw [coneInner_self,
    coneInner_comm (x ⊞₂ (y ⊞₂ z)) (x ⊞₂ y ⊞₂ z)] at h₂
  have hd :
      dist (x ⊞₂ y ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := by
    rw [dist_sq_eq]
    linarith
  exact eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).mp hd)

end FlatCone

end FlatConeAlgebra

end RationalAbcReading.Lifts.MetricCone
