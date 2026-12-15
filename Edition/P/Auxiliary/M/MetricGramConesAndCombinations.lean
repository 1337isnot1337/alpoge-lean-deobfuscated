/- Reading edition
Defines metric cones with a Gram pairing and box operation, derives metric and continuity
estimates, and constructs new combinations from finite families of coefficients.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

class GramCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  pairing2 : X → X → ℝ
  inner_comm : ∀ x y, pairing2 x y = pairing2 y x
  dist_sq_eq_integral_shiftOverlap : ∀ x y, dist x y ^ 2 = pairing2 x x + pairing2 y y - 2 * pairing2 x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  inner_smul_smul : ∀ (t : ℝ≥0) x y, pairing2 (t • x) y = t * pairing2 x y
  gramBoxSuperadditive : ∀ z x y, pairing2 z x + pairing2 z y ≤ pairing2 z (box x y)
  box_comm : ∀ x y, box x y = box y x
  box_zero : ∀ x, box x 0 = x
  smul_box : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  boxSmulAdd : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  gram_box_self : ∀ x y, pairing2 (box x y) (box x y) = pairing2 x x + pairing2 y y + 2 * pairing2 x y
  distBoxLe : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export GramCone (pairing2)
infixl:65 " ⊞ " => GramCone.box

noncomputable abbrev norm2 {X : Type*} [GramCone X] (x : X) : ℝ := dist x 0

section ConeGeometry
variable {Y : Type*} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
theorem cone_gram_comm (x y : Y) : MetricCone.pairing2 x y = MetricCone.pairing2 y x := MetricCone.inner_comm x y
theorem cone_dist_sq_eq_gram (x y : Y) : dist x y ^ 2 = MetricCone.pairing2 x x + MetricCone.pairing2 y y - 2 * MetricCone.pairing2 x y := by
  rw [MetricCone.inner_self, MetricCone.inner_self, MetricCone.dist_sq_eq_norm_sq_sub_inner]
theorem cone_gram_smul_left (t : ℝ≥0) (x y : Y) : MetricCone.pairing2 (t • x) y = t * MetricCone.pairing2 x y := MetricCone.inner_smul_left2 t x y
theorem cone_box_comm (x y : Y) : MetricCone.box x y = MetricCone.box y x := MetricCone.box_comm x y
theorem cone_box_zero (x : Y) : MetricCone.box x 0 = x := MetricCone.box_zero x
theorem cone_smul_box (t : ℝ≥0) (x y : Y) : t • MetricCone.box x y = MetricCone.box (t • x) (t • y) :=
  MetricCone.smul_box t x y
theorem cone_box_smul_same (s t : ℝ≥0) (x : Y) : MetricCone.box (s • x) (t • x) = (s + t) • x :=
  MetricCone.smul_box_smul_same s t x
theorem cone_gram_box_self (x y : Y) : MetricCone.pairing2 (MetricCone.box x y) (MetricCone.box x y) =
    MetricCone.pairing2 x x + MetricCone.pairing2 y y + 2 * MetricCone.pairing2 x y := by
  rw [MetricCone.inner_self, MetricCone.inner_self, MetricCone.inner_self, MetricCone.normOf_box_sq]
theorem cone_dist_box_left_le (x y y' : Y) : dist (MetricCone.box x y) (MetricCone.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using MetricCone.dist_box_eq_of_compatible x y x y'
end ConeGeometry

@[reducible] noncomputable def GramCone.ofClosedUnderOperations {Y : Type*} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, MetricCone.box x y ∈ S) :
    GramCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨MetricCone.box x.1 y.1, hb _ x.2 _ y.2⟩
  pairing2 x y := MetricCone.pairing2 x.1 y.1
  inner_comm x y := cone_gram_comm x.1 y.1
  dist_sq_eq_integral_shiftOverlap x y := cone_dist_sq_eq_gram x.1 y.1
  zero_smul' x := Subtype.ext (MetricCone.zero_smul' x.1)
  inner_smul_smul t x y := cone_gram_smul_left t x.1 y.1
  gramBoxSuperadditive z x y := MetricCone.inner_box_left_of_compatible z.1 x.1 y.1
  box_comm x y := Subtype.ext (cone_box_comm x.1 y.1)
  box_zero x := Subtype.ext (cone_box_zero x.1)
  smul_box t x y := Subtype.ext (cone_smul_box t x.1 y.1)
  boxSmulAdd s t x := Subtype.ext (cone_box_smul_same s t x.1)
  gram_box_self x y := cone_gram_box_self x.1 y.1
  distBoxLe x y y' := cone_dist_box_left_le x.1 y.1 y'.1

namespace GramCone
variable {X : Type*} [GramCone X]
@[simp] theorem gram_zero_left (x : X) : pairing2 0 x = 0 := by
  rw [← zero_smul' x, inner_smul_smul, NNReal.coe_zero, zero_mul]
@[simp] theorem gram_zero_right (x : X) : pairing2 x 0 = 0 := by rw [inner_comm, gram_zero_left]
theorem norm_sq_eq_weighted_step_sum (x : X) : norm2 x ^ 2 = pairing2 x x := by
  rw [dist_sq_eq_integral_shiftOverlap, gram_zero_right, gram_zero_right, mul_zero, add_zero, sub_zero]
@[simp] theorem smul_zero3 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem gram_smul_right (t : ℝ≥0) (x y : X) : pairing2 x (t • y) = t * pairing2 x y := by rw [inner_comm, inner_smul_smul, inner_comm]
theorem inner_eq_integral_mul (x y : X) : pairing2 x y = (norm2 x ^ 2 + norm2 y ^ 2 - dist x y ^ 2) / 2 := by
  rw [norm_sq_eq_weighted_step_sum, norm_sq_eq_weighted_step_sum, dist_sq_eq_integral_shiftOverlap]
  ring
theorem abs_inner_le_norm_mul_norm (x y : X) : |pairing2 x y| ≤ norm2 x * norm2 y := by
  have h₁ : dist x y ≤ norm2 x + norm2 y := dist_triangle_right x y 0
  have h₂ : |norm2 x - norm2 y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [inner_eq_integral_mul, abs_le]
  constructor <;> linarith
theorem dist_smul_smul (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap]
  simp only [inner_smul_smul, gram_smul_right]
  ring
theorem normOf_smul (t : ℝ≥0) (x : X) : norm2 (t • x) = t * norm2 x := by
  rw [norm2, norm2, ← dist_smul_smul, smul_zero3]
theorem dist_smul_same (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * norm2 x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_sq_eq_integral_shiftOverlap, norm_sq_eq_weighted_step_sum]
  simp only [inner_smul_smul, gram_smul_right]
  ring
theorem gram_sub_le_norm_mul_dist (x y y' : X) : pairing2 x y - pairing2 x y' ≤ norm2 x * dist y y' := by
  have hScaledDiffLe : ∀ t : ℝ≥0, t * (2 * (pairing2 x y - pairing2 x y' - norm2 x * dist y y')) ≤
      pairing2 y y + 2 * norm2 y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * norm2 x + norm2 y := normOf_smul t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ pairing2 y' y' := norm_sq_eq_weighted_step_sum y' ▸ sq_nonneg _
    rw [add_sq, dist_sq_eq_integral_shiftOverlap (t • x) y, dist_sq_eq_integral_shiftOverlap (t • x) y', inner_smul_smul t x y, inner_smul_smul t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (pairing2 x y - pairing2 x y' - norm2 x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((pairing2 y y + 2 * norm2 y * dist y y' + dist y y' ^ 2) / (2 * (pairing2 x y - pairing2 x y' - norm2 x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (hScaledDiffLe t) (not_le.2 ht)
theorem dist_box_le_add (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (distBoxLe x' y y'))
  rw [box_comm x y, box_comm x' y]
  exact distBoxLe y x x'
theorem dist_self_box_le_norm (x y : X) : dist x (x ⊞ y) ≤ norm2 y := by
  simpa only [box_zero, dist_comm (0 : X) y] using distBoxLe x 0 y
theorem dist_sq_midpoint_le (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := gramBoxSuperadditive z x y
  simp only [dist_sq_eq_integral_shiftOverlap, inner_smul_smul, gram_smul_right, gram_box_self]
  push_cast
  linarith
theorem continuous_inner2 : Continuous fun p : X × X => pairing2 p.1 p.2 := by
  simp only [inner_eq_integral_mul]
  fun_prop
theorem continuous_box : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_box_le_add q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem continuous_smul3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [dist_smul_smul, dist_smul_same]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm2 p.2).tendsto' p 0 (by simp)
end GramCone

structure GramCombination (X : Type*) [GramCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  weightedGeneratorSum_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  weighted_sum_smul : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  gram_comb_eq_triple_form : ∀ a b, pairing2 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace GramCombination
variable {X : Type*} [GramCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : GramCombination X ι Γ)
theorem comb_zero : c.comb 0 = 0 := by
  rw [← GramCone.zero_smul' (c.comb 0), ← c.weighted_sum_smul, smul_zero]
theorem dist_comb_sq (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [GramCone.dist_sq_eq_integral_shiftOverlap, two_mul]
  nth_rw 2 [GramCone.inner_comm (c.comb a) (c.comb b)]
  simp only [c.gram_comb_eq_triple_form, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem continuous_comb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.dist_comb_sq, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem gram_comb_sum_smul {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    pairing2 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * pairing2 (c.comb (e k)) (c.comb a) := by
  simp only [c.gram_comb_eq_triple_form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem exists_combination_of_coefficients {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : GramCombination X κ fun k l => pairing2 (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.weightedGeneratorSum_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.weighted_sum_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.gram_comb_sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [GramCone.inner_comm, c.gram_comb_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [GramCone.inner_comm]
    ring
  · simp [Pi.single_apply]
end GramCombination

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
