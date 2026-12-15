import RationalAbc.Lifts.MetricCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good reference families for the lift construction

Reading edition of Alpöge–Anonymous–Claude, Project 11.

* `P.M54950`, lines 24–25, 29–34, 39–44 and 63–66.
* `P.M22820`, lines 9–23, 25–128 and 130–141.

The external tower, filtration sum, interpolation estimate and lift map
appear as explicit interfaces. The proofs below establish the reference
norm, zero degree, quadratic lower bound and distance estimate. They also
transport these conclusions through the lift map.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.ReferenceFamily

/-! ## Scalar parameters -/

/-- The three scalar functions supplied by the lift construction. -/
structure ScalarData where
  lo : ℝ → ℝ → ℝ
  hi : ℝ → ℝ → ℝ
  increment : ℝ → ℝ

-- Project 11 · P.M54950 · lines 24–25

/-- The quadratic penalty for a reference family. -/
def penalty (D : ScalarData) (η l : ℝ) : ℝ :=
  D.lo η l * (D.hi η l - D.lo η l)

/-- The common norm of the reference family at level `j`. -/
def referenceNorm (D : ScalarData) (η l : ℝ) (j : ℕ) : ℝ :=
  D.lo η l * Real.sqrt ((2 * (j : ℝ) + 1) * D.increment η)

/-- The nonnegative radial factor used in the reference family. -/
def referenceScale (D : ScalarData) (η l : ℝ) : ℝ≥0 :=
  (D.lo η l).toNNReal

-- Project 11 · P.M54950 · lines 29–34
-- Project 11 · P.M22820 · lines 46–63, 103–111

/--
Scalar hypotheses from the external parameter estimates.

The last four fields expose the consequences of the scalar estimates
used in the reference-family proof.
-/
structure Parameters (D : ScalarData) (p n : ℕ) (t η l : ℝ) : Prop where
  length_le_prime : l ≤ (p : ℝ)
  width : η = t⁻¹ ^ 2
  large_time : (10 : ℝ) ^ 6 ≤ t
  order_le_time : (n : ℝ) ≤ t
  power_le_length : t ^ 20 ≤ l
  lower_pos : 0 < D.lo η l
  lower_le_length : D.lo η l ≤ l
  increment_le_width : D.increment η ≤ η
  exp_le : Real.exp (D.increment η) ≤ 3 / 2

namespace Parameters

variable {D : ScalarData} {p n : ℕ} {t η l : ℝ}

/-- The time parameter is at least one. -/
theorem one_le_time (h : Parameters D p n t η l) : 1 ≤ t := by
  nlinarith [h.large_time]

/-- The time parameter is positive. -/
theorem time_pos (h : Parameters D p n t η l) : 0 < t := by
  nlinarith [h.one_le_time]

/-- The width parameter is nonnegative. -/
theorem width_nonneg (h : Parameters D p n t η l) : 0 ≤ η := by
  rw [h.width]
  exact sq_nonneg _

/-- The width parameter is at most one half. -/
theorem width_le_half (h : Parameters D p n t η l) : η ≤ 1 / 2 := by
  have ht : 2 ≤ t := by nlinarith [h.large_time]
  have hinv : t⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have hinv₀ : 0 ≤ t⁻¹ := inv_nonneg.mpr h.time_pos.le
  rw [h.width]
  nlinarith [mul_le_mul hinv hinv hinv₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

-- Project 11 · P.M22820 · lines 48–56

/-- The length is at least three. -/
theorem three_le_length (h : Parameters D p n t η l) : 3 ≤ l := by
  have ht : t ≤ t ^ 20 := le_self_pow₀ h.one_le_time (by norm_num)
  nlinarith [h.power_le_length, h.large_time]

/-- The sample count is at least three. -/
theorem three_le_count (h : Parameters D p n t η l) : 3 ≤ ⌈l⌉₊ := by
  have hc : (3 : ℝ) ≤ (⌈l⌉₊ : ℝ) :=
    h.three_le_length.trans (Nat.le_ceil l)
  exact_mod_cast hc

/-- The sample count does not exceed the characteristic. -/
theorem count_le_prime (h : Parameters D p n t η l) : ⌈l⌉₊ ≤ p := by
  exact Nat.ceil_le.mpr h.length_le_prime

/-- The sample count is positive as a natural number. -/
theorem count_pos (h : Parameters D p n t η l) : 0 < ⌈l⌉₊ :=
  lt_of_lt_of_le (by norm_num : 0 < 3) h.three_le_count

/-- The sample count is positive as a real number. -/
theorem count_real_pos (h : Parameters D p n t η l) :
    (0 : ℝ) < (⌈l⌉₊ : ℝ) := by
  exact_mod_cast h.count_pos

/-- The sample count is at least three as a real number. -/
theorem three_le_count_real (h : Parameters D p n t η l) :
    (3 : ℝ) ≤ (⌈l⌉₊ : ℝ) := by
  exact_mod_cast h.three_le_count

-- Project 11 · P.M22820 · lines 60–63

/-- The normalized exponential factor satisfies the tower threshold. -/
theorem normalized_exp_le_one (h : Parameters D p n t η l) :
    2 * Real.exp (D.increment η) / (⌈l⌉₊ : ℝ) ≤ 1 := by
  rw [div_le_one h.count_real_pos]
  nlinarith [h.exp_le, h.three_le_count_real]

-- Project 11 · P.M22820 · lines 81–83

/-- The reciprocal sample count is an interpolation parameter. -/
theorem reciprocal_mem (h : Parameters D p n t η l) :
    1 / (⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg zero_le_one h.count_real_pos.le
  · rw [div_le_one h.count_real_pos]
    nlinarith [h.three_le_count_real]

/-- The complementary interpolation parameter belongs to the unit interval. -/
theorem complement_mem (h : Parameters D p n t η l) :
    1 - 1 / (⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · nlinarith [h.reciprocal_mem.2]
  · nlinarith [h.reciprocal_mem.1]

-- Project 11 · P.M22820 · lines 103–111

/-- The square root of a level increment is at most the reciprocal time. -/
theorem sqrt_increment_le (h : Parameters D p n t η l) :
    Real.sqrt (D.increment η) ≤ t⁻¹ := by
  calc
    Real.sqrt (D.increment η) ≤ Real.sqrt η :=
      Real.sqrt_le_sqrt h.increment_le_width
    _ = t⁻¹ := by
      rw [h.width, Real.sqrt_sq (inv_nonneg.mpr h.time_pos.le)]

/-- The width absorbs the square-root factor in the normalized error. -/
theorem width_mul_sqrt_two_le_one (h : Parameters D p n t η l) :
    η * Real.sqrt 2 ≤ 1 := by
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg (2 : ℝ)]
  have hm := mul_le_mul_of_nonneg_left hs h.width_nonneg
  nlinarith [h.width_le_half]

/-- The radial factor has the required real value. -/
theorem coe_referenceScale (h : Parameters D p n t η l) :
    (referenceScale D η l : ℝ) = D.lo η l := by
  exact Real.coe_toNNReal _ h.lower_pos.le

end Parameters

/-! ## Sample indices -/

-- Project 11 · P.M22820 · lines 9–12
-- Project 11 · P.M54950 · lines 39–41

/-- The consecutive integer sample points `1, …, k`. -/
def sampleIndex {k : ℕ} (i : Fin k) : ℤ :=
  ((i : ℕ) : ℤ) + 1

/-- Consecutive sample indices remain distinct in characteristic `p`. -/
theorem sampleIndex_injective {p : ℕ} (K : Type*) [Ring K] [CharP K p]
    {k : ℕ} (hk : k ≤ p) :
    Function.Injective (fun i : Fin k => (sampleIndex i : K)) := by
  intro i j hij
  simp only [sampleIndex, Int.cast_add, Int.cast_natCast, Int.cast_one,
    add_left_inj] at hij
  exact Fin.ext
    (CharP.natCast_injOn_Iio K p (i.2.trans_le hk) (j.2.trans_le hk) hij)

/-- Specialization of sample injectivity to the residue ring. -/
theorem sampleIndex_zmod_injective {p k : ℕ} [NeZero p] (hk : k ≤ p) :
    Function.Injective (fun i : Fin k => (sampleIndex i : ZMod p)) :=
  sampleIndex_injective (ZMod p) hk

/-! ## Filtration geometry -/

/--
The filtration operations used by a reference family.

The radial action is the nonnegative real action of the metric cone.
The sum and the degree come from the external filtration construction.
-/
structure Geometry (X : Type*) [MetricSpace X] [Zero X] [MulAction ℝ≥0 X] where
  combine : X → X → X
  degree : X → ℝ
  evaluate : ∀ {k : ℕ}, (Fin k → ℤ) → (Fin k → X) → ℤ → X
  dist_smul : ∀ (a : ℝ≥0) (x y : X),
    dist (a • x) (a • y) = (a : ℝ) * dist x y
  smul_origin : ∀ a : ℝ≥0, a • (0 : X) = 0
  combine_same_ray : ∀ (a b : ℝ≥0) (x : X),
    combine (a • x) (b • x) = (a + b) • x
  combine_dist : ∀ (x y u z : X),
    dist (combine x y) (combine u z) ≤ dist x u + dist y z
  degree_combine : ∀ x y : X, degree (combine x y) = degree x + degree y
  degree_smul : ∀ (a : ℝ≥0) (x : X),
    degree (a • x) = (a : ℝ) * degree x

variable {X Y : Type*}
variable [MetricSpace X] [Zero X] [MulAction ℝ≥0 X]
variable [MetricSpace Y] [Zero Y] [MulAction ℝ≥0 Y]

/-- The radial norm, expressed as the distance from the cone vertex. -/
def radialNorm (x : X) : ℝ :=
  dist x 0

/-- The radial norm is nonnegative. -/
theorem radialNorm_nonneg (x : X) : 0 ≤ radialNorm x :=
  dist_nonneg

namespace Geometry

variable (A : Geometry X)

include A in
/-- Radial homogeneity of the cone norm. -/
theorem radialNorm_smul (a : ℝ≥0) (x : X) :
    radialNorm (a • x) = (a : ℝ) * radialNorm x := by
  unfold radialNorm
  calc
    dist (a • x) 0 = dist (a • x) (a • (0 : X)) := by
      rw [A.smul_origin a]
    _ = (a : ℝ) * dist x 0 := A.dist_smul a x 0

/-- Interpolate two filtrations using nonnegative radial factors. -/
def interpolate (α : ℝ) (x y : X) : X :=
  A.combine ((1 - α).toNNReal • x) (α.toNNReal • y)

-- Project 11 · P.M22820 · lines 14–23

/-- Interpolation moves at most the prescribed fraction of the distance. -/
theorem interpolate_dist_left {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) :
    dist (A.interpolate α x y) x ≤ α * dist y x := by
  have hsum : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by nlinarith [hα.2]) hα.1,
      sub_add_cancel, Real.toNNReal_one]
  calc
    dist (A.interpolate α x y) x =
        dist (A.combine ((1 - α).toNNReal • x) (α.toNNReal • y))
          (A.combine ((1 - α).toNNReal • x) (α.toNNReal • x)) := by
      rw [A.combine_same_ray, hsum, one_smul]
      rfl
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) +
        dist (α.toNNReal • y) (α.toNNReal • x) :=
      A.combine_dist _ _ _ _
    _ = α * dist y x := by
      rw [dist_self, zero_add, A.dist_smul, Real.coe_toNNReal _ hα.1]

/-- Interpolation starts at its left endpoint. -/
theorem interpolate_zero (x y : X) :
    A.interpolate 0 x y = x := by
  apply dist_eq_zero.mp
  have h := A.interpolate_dist_left
    (α := 0) ⟨le_rfl, zero_le_one⟩ x y
  rw [zero_mul] at h
  exact le_antisymm h dist_nonneg

/-- Evaluate a family at the consecutive integer sample points. -/
def sampleEvaluation (k : ℕ) (q : ℤ → X) (σ : ℤ) : X :=
  A.evaluate (k := k) sampleIndex (fun i => q (sampleIndex i)) σ

end Geometry

/-! ## The good-reference predicate -/

-- Project 11 · P.M54950 · lines 39–41

/--
A good reference family has common radial norm and zero degree.
Its sample evaluation satisfies the quadratic and metric bounds.
-/
def GoodReference (A : Geometry X) (D : ScalarData)
    (t η l ν : ℝ) (q : ℤ → X) : Prop :=
  ∀ σ : ℤ, radialNorm (q σ) = ν ∧ A.degree (q σ) = 0 ∧
    ∀ g : X, g = A.sampleEvaluation ⌈l⌉₊ q σ →
      ((⌈l⌉₊ : ℝ) * ν) ^ 2 -
          2 * (⌈l⌉₊ : ℝ) * penalty D η l ≤ radialNorm g ^ 2 ∧
        dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

/-! ## The external tower interface -/

/--
A tower of filtrations indexed by levels and external direction data.

The compatible-pair predicate supplies the admissibility conditions for
the mixed direction and the second direction.
-/
structure Tower (A : Geometry X) (D : ScalarData)
    (E : Type*) (n : ℕ) (η l : ℝ) where
  level : ℕ → E → X
  mix : E → E → ℤ → E
  admissible : E → Prop
  compatible : E → E → Prop
  mixed_admissible : ∀ {E₁ E₂ : E}, compatible E₁ E₂ →
    ∀ σ : ℤ, admissible (mix E₁ E₂ σ)
  second_admissible : ∀ {E₁ E₂ : E}, compatible E₁ E₂ → admissible E₂
  level_norm_sq : ∀ (i : ℕ), i ≤ n → ∀ e : E, admissible e →
    radialNorm (level i e) ^ 2 = (i : ℝ) * D.increment η
  level_degree : ∀ (i : ℕ), i ≤ n → ∀ e : E, admissible e →
    A.degree (level i e) = 0
  adjacent_sum_sq : ∀ (j : ℕ), j < n →
    ∀ {E₁ E₂ : E}, compatible E₁ E₂ → ∀ σ : ℤ,
      radialNorm
          (A.combine (level (j + 1) (mix E₁ E₂ σ)) (level j E₂)) ^ 2 =
        radialNorm (level (j + 1) (mix E₁ E₂ σ)) ^ 2 +
          radialNorm (level j E₂) ^ 2
  interpolate_one : ∀ (j : ℕ), j < n → ∀ e : E, admissible e →
    A.interpolate 1 (level j e) (level (j + 1) e) = level (j + 1) e
  interpolate_to_next : ∀ (j : ℕ), j < n →
    ∀ (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    ∀ e : E, admissible e →
      dist (A.interpolate α (level j e) (level (j + 1) e))
          (level (j + 1) e) =
        (1 - α) * Real.sqrt (D.increment η)

namespace Tower

variable {A : Geometry X} {D : ScalarData}
variable {E : Type*} {n j : ℕ} {η l : ℝ}
variable (T : Tower A D E n η l)

/-- Interpolation between two adjacent tower levels. -/
def segment (j : ℕ) (α : ℝ) (e : E) : X :=
  A.interpolate α (T.level j e) (T.level (j + 1) e)

/-- The unscaled endpoint sum for the reference family. -/
def endpoint (j : ℕ) (E₁ E₂ : E) (σ : ℤ) : X :=
  A.combine (T.level (j + 1) (T.mix E₁ E₂ σ)) (T.level j E₂)

/-- The two interpolated directions in the normalized tower estimate. -/
def interpolatedPair (j : ℕ) (α : ℝ) (E₁ E₂ : E) (σ : ℤ) : X :=
  A.combine (T.segment j (1 - α) (T.mix E₁ E₂ σ))
    (T.segment j α E₂)

-- Project 11 · P.M54950 · lines 43–44

/-- The scaled reference family at level `j`. -/
def referenceFamily (j : ℕ) (E₁ E₂ : E) (σ : ℤ) : X :=
  referenceScale D η l •
    A.combine (T.segment j 1 (T.mix E₁ E₂ σ)) (T.level j E₂)

-- Project 11 · P.M22820 · lines 39–40

/-- Expand the reference family at the upper and lower endpoints. -/
theorem referenceFamily_eq (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (σ : ℤ) :
    T.referenceFamily j E₁ E₂ σ =
      referenceScale D η l • T.endpoint j E₁ E₂ σ := by
  unfold referenceFamily endpoint segment
  rw [T.interpolate_one j hj _ (T.mixed_admissible hE σ)]

-- Project 11 · P.M22820 · lines 30–38

/-- The squared norm of the endpoint sum is the sum of the level energies. -/
theorem endpoint_norm_sq (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (σ : ℤ) :
    radialNorm (T.endpoint j E₁ E₂ σ) ^ 2 =
      (2 * (j : ℝ) + 1) * D.increment η := by
  unfold endpoint
  rw [T.adjacent_sum_sq j hj hE σ,
    T.level_norm_sq (j + 1) hj _ (T.mixed_admissible hE σ),
    T.level_norm_sq j hj.le _ (T.second_admissible hE)]
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- Compute the radial norm of the endpoint sum. -/
theorem endpoint_norm (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (σ : ℤ) :
    radialNorm (T.endpoint j E₁ E₂ σ) =
      Real.sqrt ((2 * (j : ℝ) + 1) * D.increment η) := by
  rw [← T.endpoint_norm_sq hj hE σ, Real.sqrt_sq (radialNorm_nonneg _)]

-- Project 11 · P.M22820 · lines 30–43

/-- Every reference point has the prescribed norm and zero degree. -/
theorem referenceFamily_norm_degree (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (hl : 0 ≤ D.lo η l) (σ : ℤ) :
    radialNorm (T.referenceFamily j E₁ E₂ σ) = referenceNorm D η l j ∧
      A.degree (T.referenceFamily j E₁ E₂ σ) = 0 := by
  rw [T.referenceFamily_eq hj hE σ]
  constructor
  · rw [A.radialNorm_smul, T.endpoint_norm hj hE σ]
    unfold referenceScale referenceNorm
    rw [Real.coe_toNNReal _ hl]
  · rw [A.degree_smul]
    unfold endpoint
    rw [A.degree_combine,
      T.level_degree (j + 1) hj _ (T.mixed_admissible hE σ),
      T.level_degree j hj.le _ (T.second_admissible hE),
      add_zero, mul_zero]

-- Project 11 · P.M22820 · lines 84–90

/-- Adjacent levels are separated by the square root of one increment. -/
theorem adjacent_dist (hj : j < n) {e : E} (he : T.admissible e) :
    dist (T.level (j + 1) e) (T.level j e) =
      Real.sqrt (D.increment η) := by
  have h := T.interpolate_to_next j hj 0 ⟨le_rfl, zero_le_one⟩ e he
  rw [A.interpolate_zero, sub_zero, one_mul] at h
  rw [dist_comm]
  exact h

/-- Bound the displacement of the first interpolated direction. -/
theorem first_segment_dist (hj : j < n) {α : ℝ}
    (hα : 1 - α ∈ Set.Icc (0 : ℝ) 1)
    {e : E} (he : T.admissible e) :
    dist (T.segment j (1 - α) e) (T.level (j + 1) e) =
      α * Real.sqrt (D.increment η) := by
  unfold segment
  rw [T.interpolate_to_next j hj (1 - α) hα e he, sub_sub_cancel]

/-- Bound the displacement of the second interpolated direction. -/
theorem second_segment_dist (hj : j < n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {e : E} (he : T.admissible e) :
    dist (T.segment j α e) (T.level j e) ≤
      α * Real.sqrt (D.increment η) := by
  unfold segment
  exact (A.interpolate_dist_left hα _ _).trans_eq
    (by rw [T.adjacent_dist hj he])

-- Project 11 · P.M22820 · lines 79–90, 100–102

/-- Combine the displacement bounds for both directions. -/
theorem interpolatedPair_dist (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (σ : ℤ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1) :
    dist (T.interpolatedPair j α E₁ E₂ σ) (T.endpoint j E₁ E₂ σ) ≤
      α * Real.sqrt (D.increment η) +
        α * Real.sqrt (D.increment η) := by
  unfold interpolatedPair endpoint
  exact (A.combine_dist _ _ _ _).trans
    (add_le_add
      (T.first_segment_dist hj hβ (T.mixed_admissible hE σ)).le
      (T.second_segment_dist hj hα (T.second_admissible hE)))

end Tower

/-! ## External normalized tower estimates -/

-- Project 11 · P.M22820 · lines 64–73

/--
The two estimates supplied by the external tower construction.

The sample indices are arbitrary distinct residues. The norm estimate
compares the evaluation with each sample. The metric estimate applies
after division by the radial factor.
-/
structure TowerEstimates {A : Geometry X} {D : ScalarData}
    {E : Type*} {n : ℕ} {η l : ℝ}
    (T : Tower A D E n η l) (p : ℕ) : Prop where
  estimate :
    ∀ (j : ℕ), j < n →
    ∀ (k : ℕ) (indices : Fin k → ℤ) (σ : ℤ) (E₁ E₂ : E),
      3 ≤ k →
      Function.Injective (fun i => (indices i : ZMod p)) →
      2 * Real.exp (D.increment η) / (k : ℝ) ≤ 1 →
      T.compatible E₁ E₂ →
      let q := T.referenceFamily j E₁ E₂
      let g := A.evaluate indices (fun i => q (indices i)) σ
      (∀ i : Fin k,
        ((k : ℝ) * radialNorm (q (indices i))) ^ 2 - radialNorm g ^ 2 ≤
          2 * (k : ℝ) * D.lo η l * (D.hi η l - D.lo η l)) ∧
      dist (((k : ℝ≥0) * referenceScale D η l)⁻¹ • g)
          (T.interpolatedPair j (1 / (k : ℝ)) E₁ E₂ σ) ≤
        η * Real.sqrt (2 * D.increment η) / (k : ℝ)

/-! ## Scalar estimates for the rescaled error -/

-- Project 11 · P.M22820 · lines 91–97

/-- The total radial factor for a sample of size `k`. -/
def totalScale (D : ScalarData) (η l : ℝ) (k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * referenceScale D η l

variable {D : ScalarData} {p n j : ℕ} {t η l : ℝ}

/-- Express the total radial factor as a real product. -/
theorem coe_totalScale (h : Parameters D p n t η l) (k : ℕ) :
    (totalScale D η l k : ℝ) = (k : ℝ) * D.lo η l := by
  unfold totalScale
  rw [NNReal.coe_mul, h.coe_referenceScale]
  simp

/-- The total radial factor for the sample is nonzero. -/
theorem totalScale_ne_zero (h : Parameters D p n t η l) :
    totalScale D η l ⌈l⌉₊ ≠ 0 := by
  intro hz
  have hc : (totalScale D η l ⌈l⌉₊ : ℝ) = 0 := by
    rw [hz]
    rfl
  rw [coe_totalScale h] at hc
  exact (mul_pos h.count_real_pos h.lower_pos).ne' hc

-- Project 11 · P.M22820 · lines 107–127

/-- Cancel the sample count in the rescaled error. -/
theorem cancel_sample_count {k a b u : ℝ} (hk : 0 < k) :
    k * a * (b * Real.sqrt (2 * u) / k +
        (1 / k * Real.sqrt u + 1 / k * Real.sqrt u)) =
      a * ((b * Real.sqrt 2 + 2) * Real.sqrt u) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hk.ne']; ring

/-- Bound the rescaled error independently of the sample count. -/
theorem rescaled_error_le (h : Parameters D p n t η l) :
    (⌈l⌉₊ : ℝ) * D.lo η l *
        (η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ) +
          (1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η) +
            1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η))) ≤
      3 * l / t := by
  have hs : 0 ≤ Real.sqrt (D.increment η) := Real.sqrt_nonneg _
  have ha : 0 ≤ η * Real.sqrt 2 :=
    mul_nonneg h.width_nonneg (Real.sqrt_nonneg _)
  have hb : 0 ≤ η * Real.sqrt 2 + 2 := by
    nlinarith
  have hc : η * Real.sqrt 2 + 2 ≤ 3 := by
    nlinarith [h.width_mul_sqrt_two_le_one]
  have hd :
      (η * Real.sqrt 2 + 2) * Real.sqrt (D.increment η) ≤ 3 * t⁻¹ := by
    have h₁ := mul_le_mul_of_nonneg_right hc hs
    have h₂ := mul_le_mul_of_nonneg_left h.sqrt_increment_le
      (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  have hl : 0 ≤ l := by nlinarith [h.three_le_length]
  calc
    (⌈l⌉₊ : ℝ) * D.lo η l *
        (η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ) +
          (1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η) +
            1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η))) =
        D.lo η l * ((η * Real.sqrt 2 + 2) * Real.sqrt (D.increment η)) :=
      cancel_sample_count h.count_real_pos
    _ ≤ l * (3 * t⁻¹) :=
      mul_le_mul h.lower_le_length hd (mul_nonneg hb hs) hl
    _ = 3 * l / t := by
      symm
      apply (div_eq_iff h.time_pos.ne').2
      rw [mul_assoc l, mul_assoc (3 : ℝ), inv_mul_cancel₀ h.time_pos.ne']
      ring

-- Project 11 · P.M22820 · lines 74–78

/-- Convert a norm deficit into the required quadratic lower bound. -/
theorem quadratic_lower_of_deficit {k ν r : ℝ}
    (h : (k * ν) ^ 2 - r ^ 2 ≤
      2 * k * D.lo η l * (D.hi η l - D.lo η l)) :
    (k * ν) ^ 2 - 2 * k * penalty D η l ≤ r ^ 2 := by
  unfold penalty
  nlinarith [h]

/-! ## The reference family in the source cone -/

namespace Tower

variable {A : Geometry X} {E : Type*}
variable (T : Tower A D E n η l)

-- Project 11 · P.M22820 · lines 98–99

/-- Combine the sample count and the reference scale into one action. -/
theorem scaled_referenceFamily_eq (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (k : ℕ) (σ : ℤ) :
    (k : ℝ≥0) • T.referenceFamily j E₁ E₂ σ =
      totalScale D η l k • T.endpoint j E₁ E₂ σ := by
  rw [T.referenceFamily_eq hj hE σ, smul_smul]
  rfl

-- Project 11 · P.M22820 · lines 79–102

/-- Compare the normalized evaluation with the endpoint sum. -/
theorem normalized_endpoint_dist
    (h : Parameters D p n t η l) (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (σ : ℤ) (g : X)
    (hnear :
      dist ((totalScale D η l ⌈l⌉₊)⁻¹ • g)
          (T.interpolatedPair j (1 / (⌈l⌉₊ : ℝ)) E₁ E₂ σ) ≤
        η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ)) :
    dist ((totalScale D η l ⌈l⌉₊)⁻¹ • g) (T.endpoint j E₁ E₂ σ) ≤
      η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ) +
        (1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η) +
          1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η)) := by
  have hpair := T.interpolatedPair_dist hj hE σ
    h.reciprocal_mem h.complement_mem
  exact (dist_triangle _ _ _).trans (add_le_add hnear hpair)

-- Project 11 · P.M22820 · lines 91–127

/-- Undo the normalization and prove the metric bound for the evaluation. -/
theorem evaluation_dist
    (h : Parameters D p n t η l) (hj : j < n) {E₁ E₂ : E}
    (hE : T.compatible E₁ E₂) (σ : ℤ) (g : X)
    (hnear :
      dist ((totalScale D η l ⌈l⌉₊)⁻¹ • g)
          (T.interpolatedPair j (1 / (⌈l⌉₊ : ℝ)) E₁ E₂ σ) ≤
        η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ)) :
    dist g ((⌈l⌉₊ : ℝ≥0) • T.referenceFamily j E₁ E₂ σ) ≤
      3 * l / t := by
  have hdist := T.normalized_endpoint_dist h hj hE σ g hnear
  have hc := totalScale_ne_zero h
  have hcancel :
      totalScale D η l ⌈l⌉₊ • ((totalScale D η l ⌈l⌉₊)⁻¹ • g) = g := by
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  calc
    dist g ((⌈l⌉₊ : ℝ≥0) • T.referenceFamily j E₁ E₂ σ) =
        dist
          (totalScale D η l ⌈l⌉₊ • ((totalScale D η l ⌈l⌉₊)⁻¹ • g))
          (totalScale D η l ⌈l⌉₊ • T.endpoint j E₁ E₂ σ) := by
      rw [hcancel, T.scaled_referenceFamily_eq hj hE]
    _ = (totalScale D η l ⌈l⌉₊ : ℝ) *
        dist ((totalScale D η l ⌈l⌉₊)⁻¹ • g) (T.endpoint j E₁ E₂ σ) :=
      A.dist_smul _ _ _
    _ ≤ (totalScale D η l ⌈l⌉₊ : ℝ) *
        (η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ) +
          (1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η) +
            1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η))) :=
      mul_le_mul_of_nonneg_left hdist (totalScale D η l ⌈l⌉₊).coe_nonneg
    _ = (⌈l⌉₊ : ℝ) * D.lo η l *
        (η * Real.sqrt (2 * D.increment η) / (⌈l⌉₊ : ℝ) +
          (1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η) +
            1 / (⌈l⌉₊ : ℝ) * Real.sqrt (D.increment η))) := by
      rw [coe_totalScale h]
    _ ≤ 3 * l / t := rescaled_error_le h

-- Project 11 · P.M22820 · lines 45–127

/--
The tower reference family satisfies the good-reference predicate.

The first sample provides the quadratic estimate. The two adjacent
segments provide the metric estimate.
-/
theorem referenceFamily_good [Fact p.Prime] [NeZero p]
    (est : TowerEstimates T p) (h : Parameters D p n t η l)
    (hj : j < n) {E₁ E₂ : E} (hE : T.compatible E₁ E₂) :
    GoodReference A D t η l (referenceNorm D η l j)
      (T.referenceFamily j E₁ E₂) := by
  intro σ
  obtain ⟨hnorm, hdegree⟩ :=
    T.referenceFamily_norm_degree hj hE h.lower_pos.le σ
  refine ⟨hnorm, hdegree, ?_⟩
  intro g hg
  subst g
  have hinj :
      Function.Injective
        (fun i : Fin ⌈l⌉₊ => (sampleIndex i : ZMod p)) :=
    sampleIndex_zmod_injective h.count_le_prime
  obtain ⟨hdeficit, hnear⟩ :=
    est.estimate j hj ⌈l⌉₊ sampleIndex σ E₁ E₂
      h.three_le_count hinj h.normalized_exp_le_one hE
  constructor
  · let i₀ : Fin ⌈l⌉₊ := ⟨0, h.count_pos⟩
    have hfirst := hdeficit i₀
    have hfirstNorm :=
      (T.referenceFamily_norm_degree hj hE h.lower_pos.le
        (sampleIndex i₀)).1
    rw [hfirstNorm] at hfirst
    exact quadratic_lower_of_deficit
      (D := D) (η := η) (l := l) hfirst
  · exact T.evaluation_dist h hj hE σ
      (A.sampleEvaluation ⌈l⌉₊ (T.referenceFamily j E₁ E₂) σ) hnear

end Tower

/-! ## Transport through the external lift map -/

-- Project 11 · P.M22820 · lines 130–139

/--
The lift map preserves degree, norm, distance and radial scaling.
It commutes with evaluation at distinct residue classes.
-/
structure LiftMap (A : Geometry X) (B : Geometry Y) (p : ℕ) where
  push : X → Y
  degree_push : ∀ x : X, B.degree (push x) = A.degree x
  norm_push : ∀ x : X, radialNorm (push x) = radialNorm x
  dist_push : ∀ x y : X, dist (push x) (push y) = dist x y
  push_smul : ∀ (a : ℝ≥0) (x : X), push (a • x) = a • push x
  push_evaluate : ∀ {k : ℕ} (indices : Fin k → ℤ),
    Function.Injective (fun i => (indices i : ZMod p)) →
    ∀ (a : Fin k → X) (σ : ℤ),
      push (A.evaluate indices a σ) =
        B.evaluate indices (fun i => push (a i)) σ

namespace LiftMap

variable {A : Geometry X} {B : Geometry Y}
variable (S : LiftMap A B p)

/-- Transport an evaluation at consecutive sample indices. -/
theorem push_sampleEvaluation [NeZero p] {k : ℕ} (hk : k ≤ p)
    (q : ℤ → X) (σ : ℤ) :
    S.push (A.sampleEvaluation k q σ) =
      B.sampleEvaluation k (S.push ∘ q) σ := by
  unfold Geometry.sampleEvaluation
  exact S.push_evaluate sampleIndex (sampleIndex_zmod_injective hk)
    (fun i => q (sampleIndex i)) σ

/-- The lift map transports the good-reference predicate. -/
theorem goodReference_push [NeZero p] {ν : ℝ} {q : ℤ → X}
    (hk : ⌈l⌉₊ ≤ p) (hq : GoodReference A D t η l ν q) :
    GoodReference B D t η l ν (S.push ∘ q) := by
  intro σ
  obtain ⟨hnorm, hdegree, heval⟩ := hq σ
  refine ⟨?_, ?_, ?_⟩
  · change radialNorm (S.push (q σ)) = ν
    rw [S.norm_push, hnorm]
  · change B.degree (S.push (q σ)) = 0
    rw [S.degree_push, hdegree]
  · intro g hg
    obtain ⟨hquad, hdist⟩ := heval (A.sampleEvaluation ⌈l⌉₊ q σ) rfl
    rw [hg, ← S.push_sampleEvaluation hk q σ, S.norm_push]
    constructor
    · exact hquad
    · change dist (S.push (A.sampleEvaluation ⌈l⌉₊ q σ))
        ((⌈l⌉₊ : ℝ≥0) • S.push (q σ)) ≤ 3 * l / t
      rw [← S.push_smul, S.dist_push]
      exact hdist

end LiftMap

/-! ## The simultaneous reference-family theorem -/

-- Project 11 · P.M54950 · lines 63–66
-- Project 11 · P.M22820 · lines 130–141

/-- The external tower and its lift into the target filtration cone. -/
structure LiftSystem (A : Geometry X) (B : Geometry Y)
    (D : ScalarData) (E : Type*) (p n : ℕ) (η l : ℝ) where
  tower : Tower A D E n η l
  estimates : TowerEstimates tower p
  lift : LiftMap A B p

namespace LiftSystem

variable {A : Geometry X} {B : Geometry Y} {E : Type*}
variable (S : LiftSystem A B D E p n η l)

/--
Both the original reference family and its pushed-forward image satisfy
the good-reference predicate with the same norm and penalty.
-/
theorem referenceFamily_good [Fact p.Prime] [NeZero p]
    (h : Parameters D p n t η l) (hj : j < n)
    {E₁ E₂ : E} (hE : S.tower.compatible E₁ E₂) :
    GoodReference A D t η l (referenceNorm D η l j)
        (S.tower.referenceFamily j E₁ E₂) ∧
      GoodReference B D t η l (referenceNorm D η l j)
        (fun σ => S.lift.push (S.tower.referenceFamily j E₁ E₂ σ)) := by
  have hsource :=
    S.tower.referenceFamily_good S.estimates h hj hE
  exact ⟨hsource, S.lift.goodReference_push h.count_le_prime hsource⟩

end LiftSystem

end RationalAbcReading.Lifts.ReferenceFamily
