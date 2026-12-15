/- Reading edition
Defines metric cones with a symmetric Gram pairing, ℝ≥0 scaling and a box sum, derives
zero, scaling, Cauchy–Schwarz and continuity identities, and builds Gram combinations
realizing prescribed Gram matrices.
-/

module

public import P.Analytic.L.LibraryRootAggregator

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
  gram_add_le_box : ∀ z x y, pairing2 z x + pairing2 z y ≤ pairing2 z (box x y)
  box_comm : ∀ x y, box x y = box y x
  box_zero : ∀ x, box x 0 = x
  smul_box : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  boxSmulAdd : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  gram_box_self2 : ∀ x y, pairing2 (box x y) (box x y) = pairing2 x x + pairing2 y y + 2 * pairing2 x y
  box_dist_le : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export GramCone (pairing2)
infixl:65 " ⊞ " => GramCone.box

noncomputable abbrev norm2 {X : Type*} [GramCone X] (x : X) : ℝ := dist x 0

section Comparison2
variable {Y : Type*} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
theorem cone_gram_comm (x y : Y) : MetricCone.pairing2 x y = MetricCone.pairing2 y x := by
  exact MetricCone.inner_comm x y
theorem cone_dist_sq_eq_gram (x y : Y) : dist x y ^ 2 = MetricCone.pairing2 x x + MetricCone.pairing2 y y - 2 * MetricCone.pairing2 x y := by
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.inner_self, MetricCone.inner_self]
theorem cone_gram_smul_left (t : ℝ≥0) (x y : Y) : MetricCone.pairing2 (t • x) y = t * MetricCone.pairing2 x y := by
  exact MetricCone.inner_smul_left2 t x y
theorem cone_box_comm (x y : Y) : MetricCone.box x y = MetricCone.box y x := by
  exact MetricCone.box_comm x y
theorem cone_box_zero (x : Y) : MetricCone.box x 0 = x := by
  exact MetricCone.box_zero x
theorem cone_smul_box (t : ℝ≥0) (x y : Y) : t • MetricCone.box x y = MetricCone.box (t • x) (t • y) := by
  exact MetricCone.smul_box t x y
theorem cone_box_smul_same (s t : ℝ≥0) (x : Y) : MetricCone.box (s • x) (t • x) = (s + t) • x := by
  exact MetricCone.smul_box_smul_same s t x
theorem cone_gram_box_self (x y : Y) : MetricCone.pairing2 (MetricCone.box x y) (MetricCone.box x y) =
    MetricCone.pairing2 x x + MetricCone.pairing2 y y + 2 * MetricCone.pairing2 x y := by
  rw [MetricCone.inner_self, MetricCone.normOf_box_sq, MetricCone.inner_self, MetricCone.inner_self]
theorem cone_dist_box_left_le (x y y' : Y) : dist (MetricCone.box x y) (MetricCone.box x y') ≤ dist y y' := by
  have h := MetricCone.dist_box_eq_of_compatible x y x y'
  rwa [dist_self, zero_add] at h
end Comparison2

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
  gram_add_le_box z x y := MetricCone.inner_box_left_of_compatible z.1 x.1 y.1
  box_comm x y := Subtype.ext (cone_box_comm x.1 y.1)
  box_zero x := Subtype.ext (cone_box_zero x.1)
  smul_box t x y := Subtype.ext (cone_smul_box t x.1 y.1)
  boxSmulAdd s t x := Subtype.ext (cone_box_smul_same s t x.1)
  gram_box_self2 x y := cone_gram_box_self x.1 y.1
  box_dist_le x y y' := cone_dist_box_left_le x.1 y.1 y'.1

namespace GramCone
variable {X : Type*} [GramCone X]
@[simp] theorem gram_zero_left (x : X) : pairing2 0 x = 0 := by
  have h := inner_smul_smul (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem gram_zero_right (x : X) : pairing2 x 0 = 0 := by
  rw [inner_comm]
  exact gram_zero_left x
theorem norm_sq_eq_weighted_step_sum (x : X) : norm2 x ^ 2 = pairing2 x x := by
  have h := dist_sq_eq_integral_shiftOverlap x 0
  simp only [gram_zero_right, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem smul_zero3 (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem gram_smul_right (t : ℝ≥0) (x y : X) : pairing2 x (t • y) = t * pairing2 x y := by
  rw [inner_comm x (t • y), inner_smul_smul, inner_comm y x]
theorem inner_eq_integral_mul (x y : X) : pairing2 x y = (norm2 x ^ 2 + norm2 y ^ 2 - dist x y ^ 2) / 2 := by
  have h := dist_sq_eq_integral_shiftOverlap x y
  rw [norm_sq_eq_weighted_step_sum, norm_sq_eq_weighted_step_sum]
  linarith
theorem abs_inner_le_norm_mul_norm (x y : X) : |pairing2 x y| ≤ norm2 x * norm2 y := by
  have hDistLeSum : dist x y ≤ norm2 x + norm2 y := dist_triangle_right x y 0
  have hNormDiffLe : |norm2 x - norm2 y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ norm2 x := dist_nonneg
  have hy : 0 ≤ norm2 y := dist_nonneg
  have hDistSqLe : dist x y ^ 2 ≤ (norm2 x + norm2 y) ^ 2 := pow_le_pow_left₀ hd hDistLeSum 2
  have hNormDiffSqLe : (norm2 x - norm2 y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hNormDiffLe 2
  rw [inner_eq_integral_mul, abs_le]
  constructor <;> nlinarith
theorem dist_smul_smul (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap, inner_smul_smul, inner_smul_smul, gram_smul_right, gram_smul_right, inner_smul_smul, gram_smul_right]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem normOf_smul (t : ℝ≥0) (x : X) : norm2 (t • x) = t * norm2 x := by
  unfold norm2
  conv_lhs => rw [← smul_zero3 (X := X) t]
  exact dist_smul_smul t x 0
theorem dist_smul_smul3 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * norm2 x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * norm2 x) ^ 2 := by
    rw [mul_pow, sq_abs, norm_sq_eq_weighted_step_sum, dist_sq_eq_integral_shiftOverlap]
    simp only [inner_smul_smul, gram_smul_right]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem gram_sub_le_norm_mul_dist (x y y' : X) : pairing2 x y - pairing2 x y' ≤ norm2 x * dist y y' := by
  set d := dist y y'
  set K := pairing2 y y + 2 * norm2 y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (pairing2 x y - pairing2 x y' - norm2 x * d)) ≤ K := by
    intro t
    have hTriangle : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg hTriangle 2
    have hDistSmulLe : dist (t • x) y ≤ t * norm2 x + norm2 y :=
      calc dist (t • x) y ≤ norm2 (t • x) + norm2 y := dist_triangle_right _ _ _
        _ = t * norm2 x + norm2 y := by rw [normOf_smul]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ pairing2 y' y' := by rw [← norm_sq_eq_weighted_step_sum]; positivity
    have hmul : dist (t • x) y * d ≤ (t * norm2 x + norm2 y) * d := mul_le_mul_of_nonneg_right hDistSmulLe hd
    rw [add_sq, dist_sq_eq_integral_shiftOverlap (t • x) y, dist_sq_eq_integral_shiftOverlap (t • x) y', inner_smul_smul t x y, inner_smul_smul t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (pairing2 x y - pairing2 x y' - norm2 x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (pairing2 x y - pairing2 x y' - norm2 x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem dist_box_le_add (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [box_comm x y, box_comm x' y]
    exact box_dist_le y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := box_dist_le x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem dist_self_box_le_norm (x y : X) : dist x (x ⊞ y) ≤ norm2 y := by
  have h := box_dist_le x 0 y
  rw [box_zero, dist_comm (0 : X) y] at h
  exact h
theorem dist_sq_le_of_segment (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hEq := gram_add_le_box z x y
  simp only [dist_sq_eq_integral_shiftOverlap, inner_smul_smul, gram_smul_right, gram_box_self2]
  push_cast
  nlinarith
theorem continuous_inner2 : Continuous fun p : X × X => pairing2 p.1 p.2 := by
  have h : (fun p : X × X => pairing2 p.1 p.2) = fun p => (norm2 p.1 ^ 2 + norm2 p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact inner_eq_integral_mul p.1 p.2
  rw [h]
  fun_prop
theorem continuous_box : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => dist_box_le_add q.1 p.1 q.2 p.2) hlim
theorem continuous_smul3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm2 p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [dist_smul_smul, dist_smul_smul3] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end GramCone

structure GramCombination (X : Type*) [GramCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  weightedGeneratorSum_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  weighted_sum_smul : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  gram_comb_eq_triple_form : ∀ a b, pairing2 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace GramCombination
variable {X : Type*} [GramCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : GramCombination X ι Γ)
theorem comb_zero : c.comb 0 = 0 := by
  have h := c.weighted_sum_smul 0 0
  rw [zero_smul, GramCone.zero_smul'] at h
  exact h
theorem dist_comb_sq (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * pairing2 (c.comb a) (c.comb b) = pairing2 (c.comb a) (c.comb b) + pairing2 (c.comb b) (c.comb a) := by
    rw [GramCone.inner_comm (c.comb b) (c.comb a)]
    ring
  rw [GramCone.dist_sq_eq_integral_shiftOverlap, hsym]
  simp only [c.gram_comb_eq_triple_form, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem continuous_comb : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hDistFormula : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.dist_comb_sq, Real.sqrt_sq dist_nonneg]
  rw [hDistFormula]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem gram_comb_sum_smul {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    pairing2 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * pairing2 (c.comb (e k)) (c.comb a) := by
  simp only [c.gram_comb_eq_triple_form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem exists_combination_of_coefficients {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : GramCombination X κ fun k l => pairing2 (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have hCombAdd : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.weightedGeneratorSum_add]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hCombSmul : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.weighted_sum_smul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, pairing2 (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * pairing2 (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.gram_comb_sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [GramCone.inner_comm, c.gram_comb_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [GramCone.inner_comm]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), hCombAdd, hCombSmul, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end GramCombination

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
