import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact

/-!
# Hadamard spaces and metric cones for the lift family

Reading edition of Alpöge–Anonymous–Claude, project 11:
`P.M44698` (lines 13–15), `P.M27586` (lines 10–92), `P.M08252` (lines 17–24),
`P.M70436` (lines 13–24), `P.M50574` (lines 17–100),
`P.M03765` (lines 27–34), and `P.M40305` (lines 13–24).

The lift family (`Integration/Lifts.lean`) operates inside spaces of valued lattices and
filtrations equipped with a complete CAT(0) (Hadamard) metric and a nonnegative radial
scaling action. This module isolates that abstract geometric foundation:

* A `HadamardSpace` (`P.M44698`) is a complete metric space in which every pair `(x, y)`
  has a midpoint satisfying the Bruhat–Tits CN (semi-parallelogram) inequality.
* Completeness makes the set of attainable parameters closed (`P.M27586`).
  A gap would have two endpoints in the set, so its midpoint would belong to the
  set as well. This gives `geodesic x y t` at every `t ∈ [0, 1]` (`P.M08252`).
* A `MetricCone` (`P.M70436`) equips a metric space with a vertex `0` and an `ℝ≥0`-action
  whose distances scale homogeneously and move linearly along rays. Its radial norm is
  `coneNorm x = dist x 0`, and its polar pairing is
  `coneInner x y = (coneNorm x ^ 2 + coneNorm y ^ 2 - dist x y ^ 2) / 2`.
* Combining both structures (`P.M50574`) forces radial homogeneity of the polar pairing:
  `coneInner (a • x) y = a * coneInner x y`. Applying the CN inequality along the radial
  geodesic `t ↦ t • x` gives `a * coneInner x y ≤ coneInner (a • x) y` for `a ≤ 1`;
  applying it again to `(y, a • x)` gives the reverse bound when `a > 0`.
  The zero case is immediate. For `a > 1` apply the result to `a⁻¹` and `a • x`.
-/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts

-- Project 11 · P.M44698 · lines 13–15
/-- A complete CAT(0) (Hadamard) metric space: every pair of points admits a midpoint
satisfying the Bruhat–Tits CN inequality. -/
class HadamardSpace (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
  exists_midpoint : ∀ x y : X, ∃ m : X, ∀ z,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

namespace HadamardSpace

-- Project 11 · P.M27586 · lines 10–24
private theorem Icc_subset_of_isClosed_midpoint {S : Set ℝ} (hc : IsClosed S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hm : ∀ s ∈ S, ∀ t ∈ S, (s + t) / 2 ∈ S) :
    Icc (0 : ℝ) 1 ⊆ S := by
  intro t ht
  obtain ⟨a, ⟨haS, hat⟩, ha⟩ :=
    (isCompact_Icc.inter_left hc : IsCompact (S ∩ Icc 0 t)).exists_isGreatest
      ⟨0, h0, le_rfl, ht.1⟩
  obtain ⟨b, ⟨hbS, hbt⟩, hb⟩ :=
    (isCompact_Icc.inter_left hc : IsCompact (S ∩ Icc t 1)).exists_isLeast
      ⟨1, h1, ht.2, le_rfl⟩
  have hab := hm a haS b hbS
  rcases le_total ((a + b) / 2) t with h | h
  · have : (a + b) / 2 ≤ a := ha ⟨hab, by linarith [hat.1, hbt.1, ht.1], h⟩
    have : t = a := by linarith [hat.2, hbt.1]
    exact this ▸ haS
  · have : b ≤ (a + b) / 2 := hb ⟨hab, h, by linarith [hat.2, hbt.2, ht.2]⟩
    have : t = b := by linarith [hat.2, hbt.1]
    exact this ▸ hbS

section GeodesicConstruction

variable {X : Type*} [MetricSpace X]

-- Project 11 · P.M27586 · lines 28–29
/-- The point `p` satisfies the CAT(0) CN inequality at parameter `t` between `x` and `y`. -/
def IsGeodesicPoint (x y : X) (t : ℝ) (p : X) : Prop :=
  ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

variable {x y p q : X} {s t : ℝ}

-- Project 11 · P.M27586 · lines 32–49
private theorem IsGeodesicPoint.dist_left_le (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x p ≤ t * dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have := h x
  rw [dist_self] at this
  linarith

private theorem IsGeodesicPoint.dist_right_le (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist p y ≤ (1 - t) * dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.2 ht.2) dist_nonneg)
  have := h y
  rw [dist_self, dist_comm y x, dist_comm y p] at this
  linarith

private theorem IsGeodesicPoint.dist_left (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x p = t * dist x y := by
  linarith [h.dist_left_le ht, h.dist_right_le ht, dist_triangle x p y]

private theorem IsGeodesicPoint.dist_right (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist p y = (1 - t) * dist x y := by
  linarith [h.dist_left_le ht, h.dist_right_le ht, dist_triangle x p y]

-- Project 11 · P.M27586 · lines 51–60
private theorem IsGeodesicPoint.dist_eq (hp : IsGeodesicPoint x y s p) (hq : IsGeodesicPoint x y t q)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist p q = |s - t| * dist x y := by
  apply le_antisymm
  · refine le_of_sq_le_sq ?_ (mul_nonneg (abs_nonneg _) dist_nonneg)
    have := hq p
    rw [dist_comm p x, hp.dist_left hs, hp.dist_right hs] at this
    rw [mul_pow, sq_abs]
    linarith
  · have := abs_dist_sub_le p q x
    rwa [dist_comm p x, dist_comm q x, hp.dist_left hs, hq.dist_left ht, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg] at this

-- Project 11 · P.M27586 · lines 63–68
private theorem IsGeodesicPoint.midpoint (hp : IsGeodesicPoint x y s p) (hq : IsGeodesicPoint x y t q)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {m : X}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) :
    IsGeodesicPoint x y ((s + t) / 2) m := fun z => by
  have h := hm z
  rw [hp.dist_eq hq hs ht, mul_pow, sq_abs] at h
  linarith [hp z, hq z]

-- Project 11 · P.M27586 · lines 70–80
private theorem isClosed_geodesicParams [CompleteSpace X] (x y : X) :
    IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ p, IsGeodesicPoint x y t p} := by
  refine IsSeqClosed.isClosed fun u t hu hut =>
    ⟨isClosed_Icc.mem_of_tendsto hut (.of_forall fun n => (hu n).1), ?_⟩
  choose p hp using fun n => (hu n).2
  have hc : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h := (cauchySeq_iff_tendsto_dist_atTop_0.1 hut.cauchySeq).mul_const (dist x y)
    rw [zero_mul] at h
    exact h.congr fun n => by rw [(hp n.1).dist_eq (hp n.2) (hu _).1 (hu _).1, Real.dist_eq]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist ha).pow 2) ?_ fun n => hp n z⟩
  exact (((hut.const_sub 1).mul_const _).add (hut.mul_const _)).sub
    ((hut.mul (hut.const_sub 1)).mul_const _)

-- Project 11 · P.M27586 · lines 82–92
theorem exists_geodesic [HadamardSpace X] (x y : X) (t : ℝ) :
    ∃ p : X, t ∈ Icc (0 : ℝ) 1 → ∀ z,
      dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have h := Icc_subset_of_isClosed_midpoint (isClosed_geodesicParams x y)
      ⟨by simp, x, fun z => by simp⟩ ⟨by simp, y, fun z => by simp⟩ ?_ ht
    · obtain ⟨p, hp⟩ := h.2
      exact ⟨p, fun _ => hp⟩
    · rintro r ⟨hr, p, hp⟩ s ⟨hs, q, hq⟩
      obtain ⟨m, hm⟩ := HadamardSpace.exists_midpoint p q
      exact ⟨⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩, m, hp.midpoint hq hr hs hm⟩
  · exact ⟨x, fun h => absurd h ht⟩

end GeodesicConstruction

section GeodesicAPI

variable {X : Type*} [MetricSpace X] [HadamardSpace X]

-- Project 11 · P.M08252 · lines 20–24
/-- Constant-speed CAT(0) geodesic point at parameter `t ∈ [0, 1]` from `x` to `y`. -/
def geodesic (x y : X) (t : ℝ) : X := (exists_geodesic x y t).choose

/-- Canonical CAT(0) geodesic midpoint of `x` and `y`. -/
def mid (x y : X) : X := geodesic x y (1 / 2)

/-- Full Bruhat–Tits CN inequality along `geodesic x y t`. -/
theorem cn_inequality (x y z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (geodesic x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (exists_geodesic x y t).choose_spec ht z

-- Project 11 · P.M03765 · lines 27–34
theorem dist_geodesic_left (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (geodesic x y t) = t * dist x y :=
  IsGeodesicPoint.dist_left (fun z => cn_inequality x y z ht) ht

theorem dist_geodesic_right (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (geodesic x y t) y = (1 - t) * dist x y :=
  IsGeodesicPoint.dist_right (fun z => cn_inequality x y z ht) ht

/-- Any point with distances `≤ t · d(x, y)` from `x` and `≤ (1 - t) · d(x, y)` from `y`
must equal `geodesic x y t`. -/
theorem eq_geodesic_of_dist_le {x y p : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : dist x p ≤ t * dist x y) (h₂ : dist p y ≤ (1 - t) * dist x y) :
    p = geodesic x y t := by
  have hcn := cn_inequality x y p ht
  have hd1 : dist p x ^ 2 ≤ (t * dist x y) ^ 2 := by
    rw [dist_comm]
    exact pow_le_pow_left₀ dist_nonneg h₁ 2
  have hd2 : dist p y ^ 2 ≤ ((1 - t) * dist x y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h₂ 2
  have hsq : dist p (geodesic x y t) ^ 2 ≤ 0 := by
    nlinarith [ht.1, ht.2, sq_nonneg (dist x y)]
  exact eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hsq (sq_nonneg _)))

end GeodesicAPI

end HadamardSpace

-- Project 11 · P.M70436 · lines 13–16
/-- A metric cone: a metric space with vertex `0` and an `ℝ≥0` radial scaling action whose
distances scale homogeneously and move linearly along each ray. -/
class MetricCone (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  dist_smul : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  dist_smul_ray : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a : ℝ) - b| * dist x 0

namespace MetricCone

section Metric

variable {X : Type*} [MetricSpace X] [MetricCone X]

-- Project 11 · P.M70436 · lines 20–21
/-- Radial norm `‖x‖ = dist x 0` in a metric cone. -/
def coneNorm (x : X) : ℝ := dist x 0

/-- Polar inner-product pairing `⟨x, y⟩ = (‖x‖² + ‖y‖² - dist(x, y)²) / 2` in a metric cone. -/
def coneInner (x y : X) : ℝ := (coneNorm x ^ 2 + coneNorm y ^ 2 - dist x y ^ 2) / 2

-- Project 11 · P.M50574 · lines 17–53
theorem smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem coneNorm_nonneg (x : X) : 0 ≤ coneNorm x := dist_nonneg

theorem coneNorm_zero : coneNorm (0 : X) = 0 := dist_self _

theorem coneNorm_smul (a : ℝ≥0) (x : X) : coneNorm (a • x) = a * coneNorm x := by
  rw [coneNorm, coneNorm, ← dist_smul, smul_zero]

theorem coneInner_comm (x y : X) : coneInner x y = coneInner y x := by
  rw [coneInner, coneInner, dist_comm, add_comm]

theorem coneInner_self (x : X) : coneInner x x = coneNorm x ^ 2 := by
  simp [coneInner]

theorem coneInner_zero_right (x : X) : coneInner x 0 = 0 := by
  simp [coneInner, coneNorm]

theorem coneInner_zero_left (x : X) : coneInner 0 x = 0 := by
  rw [coneInner_comm, coneInner_zero_right]

theorem dist_sq_eq (x y : X) : dist x y ^ 2 = coneNorm x ^ 2 + coneNorm y ^ 2 - 2 * coneInner x y := by
  rw [coneInner]
  ring

theorem coneInner_smul_both (a : ℝ≥0) (x y : X) :
    coneInner (a • x) (a • y) = a ^ 2 * coneInner x y := by
  rw [coneInner, coneInner, coneNorm_smul, coneNorm_smul, dist_smul]
  ring

-- Project 11 · P.M40305 · lines 13–24
/-- Triangle inequality for the cone norm. -/
theorem coneNorm_le_add_dist (x y : X) : coneNorm x ≤ coneNorm y + dist x y := by
  unfold coneNorm
  linarith [dist_triangle x y 0]

/-- Cauchy–Schwarz upper bound for the polar pairing on any metric cone. -/
theorem coneInner_le_mul_coneNorm (x y : X) : coneInner x y ≤ coneNorm x * coneNorm y := by
  have h₁ := coneNorm_le_add_dist x y
  have h₂ := coneNorm_le_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (coneNorm x - coneNorm y)) * (dist x y + (coneNorm x - coneNorm y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold coneInner
  nlinarith

end Metric

section HadamardCone

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M70436 · lines 23–24
/-- Geodesic cone addition `x ⊞₂ y = 2 • mid(x, y)`. -/
def box (x y : X) : X := (2 : ℝ≥0) • HadamardSpace.mid x y

-- Project 11 · P.M50574 · lines 64–100
theorem geodesic_ray (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    HadamardSpace.geodesic (a • x) (b • x) t = c • x := by
  refine (HadamardSpace.eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_smul_ray, dist_smul_ray, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_smul_ray, dist_smul_ray, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem geodesic_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) :
    HadamardSpace.geodesic 0 x t = t • x := by
  have := geodesic_ray x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

private theorem mul_coneInner_le_smul {a : ℝ≥0} (ha : a ≤ 1) (x y : X) :
    a * coneInner x y ≤ coneInner (a • x) y := by
  have h := HadamardSpace.cn_inequality 0 x y (t := a) ⟨a.2, ha⟩
  rw [geodesic_zero_left x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [coneInner, coneInner, coneNorm_smul]
  simp only [coneNorm]
  linarith

private theorem coneInner_smul_left_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) :
    coneInner (a • x) y = a * coneInner x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', coneInner_zero_left]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (mul_coneInner_le_smul ha x y)
  have h := mul_coneInner_le_smul ha y (a • x)
  rw [coneInner_smul_both, coneInner_comm y, coneInner_comm y] at h
  linarith

/-- Radial homogeneity of the polar pairing on a complete CAT(0) metric cone:
`⟨a • x, y⟩ = a · ⟨x, y⟩`. -/
theorem coneInner_smul_left (a : ℝ≥0) (x y : X) : coneInner (a • x) y = a * coneInner x y := by
  rcases le_total a 1 with ha | ha
  · exact coneInner_smul_left_of_le_one ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := coneInner_smul_left_of_le_one (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem coneInner_smul_right (a : ℝ≥0) (x y : X) : coneInner x (a • y) = a * coneInner x y := by
  rw [coneInner_comm, coneInner_smul_left, coneInner_comm]

end HadamardCone

end MetricCone

end RationalAbcReading.Lifts
